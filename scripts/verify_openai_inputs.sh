#!/usr/bin/env bash
# Build the shared sources on the toolchain of the published kernel exports.
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1

cd "$(dirname "$0")/.."
root=$PWD
src=$root/scripts/upstreams/checked
cache=${LEGENDRE_INPUT_CACHE:-"$root/.lake"}/checked-inputs
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
mathrev=d13f23b723b8a846827a245b89c10fc7d3f11612
parser=$(lean --print-prefix)/src/lean/LeanExport/Parse.lean

verify_digest() {
  [[ -f "$2" ]] && printf '%s  %s\n' "$1" "$2" | sha256sum --check --status
}

verify_digest 93eb2df13abd809e8ec040acc544d0030a01024cd47e7d2c27455f8debb97972 "$parser" ||
  { echo 'Expected the Lean 4.36.0 export reader' >&2; exit 1; }

mkdir -p "$cache"
cd "$cache"
exec 9>.lock
flock -n 9 || { echo "Replay already running in $PWD" >&2; exit 1; }
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
printf '%s\n' "$ELAN_TOOLCHAIN" > lean-toolchain
math=$PWD/.lake/packages/mathlib
if [[ ! -d "$math/.git" ]]; then
  git init -q "$math"
  git -C "$math" remote add origin https://github.com/leanprover-community/mathlib4.git
fi
if ! git -C "$math" rev-parse --verify HEAD >/dev/null 2>&1; then
  git -C "$math" fetch --depth 1 origin "$mathrev"
  git -C "$math" checkout --detach FETCH_HEAD
fi
[[ $(git -C "$math" rev-parse HEAD) == "$mathrev" ]] && git -C "$math" diff --quiet HEAD -- ||
  { echo 'Expected a clean, pinned Mathlib checkout' >&2; exit 1; }
(cd "$math" && lake exe cache get)
paths=$(cd "$math" && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD:$paths"

# Lean 4.34 predates LeanExport.Parse. Compile the pinned reader with the
# older compiler so its output goes through that compiler's kernel.
cp "$parser" Parse.lean
lean -o Parse.olean -c Parse.c Parse.lean
leanc -O2 -DLEAN_EXPORTING -shared -fPIC -o libParse.so Parse.c
cp "$src"/*.lean .
lean -o Replay.olean Replay.lean
mkdir -p LegendreConjecture/Frontier
for m in IntervalPowers PowerFilterCount PronicPowerDistance AbcSpecialization ZetaHalfPlane \
    Basic GapPacking Frontier/PrimeGaps PrimePowers Frontier/SquarePsi OneSidedKernel \
    ZetaZeroWindow OneSidedZeros PronicSignal WindowEnergy MovingWindowCriterion \
    IntervalMultiples IntervalUpperSieve ShellEnergy CutoffMoment FrequencyMass UniformWindows \
    PrimeSignalEnergy DeficitTransfer LongWindowCriterion MovingRadical RadicalExponents \
    SpacingGap SpacingRadical HyperbolaForest RowGeometry MovingRadicalRows \
    VerticalInversion LogTransform PrimeTransform CircleResidues ZetaPrincipalPart ZetaCircles \
    TangentGeometry LogTransformDecay ExpandingIntegral TangentIntegral TangentLimit \
    ZetaAbsolute ZetaGrowthTransfer ZetaDifference ZetaDifferenceSum ZetaCenterBound \
    JensenZeros ZetaUnitCount ZetaStripGrowth GammaGrowth ZetaDiskMass RemoveZeros \
    FactoredGrowth FactoredLogDerivative DiskLogDerivative TangentAvoidance ZetaCircleBound \
    ResidueSummability GuinandWeil CutoffNormalization \
    ZeroBands CosineEnergy LogAnchorSpacing SeparatedEnergy AnchorEnergy FullCutoff \
    AverageEnergy CutoffGrid PeakPacking CosinePeakCount DyadicCancellation \
    AverageCancellation SmoothedIndicator SpectralBox PoleError TrivialZeroError ZeroTail \
    ZeroSmoothing SchwartzDensity ExplicitFormulaError PairedZero ExceptionalTransfer \
    SquareTest TrivialResidues SquareTransformValues TrivialMultiplicity ReflectedZeros \
    ZetaHalfValue SquareResidueSum SquareExplicitFormula ShrinkingMargin \
    CompressedWindow BroadMass ExteriorKernel ExteriorPenalty ExteriorMargin ScaledAverage \
    KernelMass PowerBins PrimeBalance CubicTail KernelContinuity LinearOffset LocalPowers \
    LocalPrimeWeight LogarithmicTail LocalPrimeScore Overshoot RadicalFiber HarmonicSieve \
    LinearSieve DensityTransfer SineMajorant EnvelopeSum NearEnvelope FarEnvelope ExteriorBudget PointwiseAverage \
    LogSlack PairWindow PairEnergy PairCutoff PairHeights PairCorrelation PairTransfer \
    SineDensity SineDomination SineProbe SinePeriod SineStrips SineLeakage SineResidual SineSignal \
    SineTransfer CurvatureKernel CurvatureGram MontgomeryBend CurvatureGrid CurvatureApprox \
    CurvatureBound CurvatureLimit CurvatureTransfer; do
  cp "$root/LegendreConjecture/$m.lean" "LegendreConjecture/$m.lean"
  lean -o "LegendreConjecture/$m.olean" "LegendreConjecture/$m.lean"
done

names_ready=0
prepare_slice() {
  local family=$1 name=$2 sha=$3 expected=$4
  shift 4
  if verify_digest "$expected" "$name.ndjson" 2>/dev/null; then
    return
  fi
  if (( ! names_ready )); then
    lean MathlibNames.lean
    names_ready=1
  fi
  local full="$name.solution.ndjson"
  if ! verify_digest "$sha" "$full" 2>/dev/null; then
    curl -fLsS --retry 3 "https://math.mit.edu/~drew/$family/exports/$full.zst" -o "$full.zst"
    if command -v zstd >/dev/null; then
      zstd -dc "$full.zst" > "$full.tmp"
    else
      python3 - "$full.zst" "$full.tmp" <<'PY'
from compression import zstd
import shutil
import sys
with zstd.open(sys.argv[1]) as src, open(sys.argv[2], "wb") as dst:
    shutil.copyfileobj(src, dst, 1024 * 1024)
PY
    fi
    verify_digest "$sha" "$full.tmp" || { echo "Wrong digest for $name" >&2; exit 1; }
    mv "$full.tmp" "$full"
  fi
  python3 "$src/slice_export.py" "$full" "$name.ndjson" mathlib.names "$@"
  verify_digest "$expected" "$name.ndjson" || { echo "Unexpected proof slice for $name" >&2; exit 1; }
}

prepare_slice abc ClassicalABC cc285f15a6f4141e1078a8e87a9182932f175a30af24362ebade5f63fd496f3c \
  1a7754202964c2ad089fae8317205c8bf8b43040882750a72748de8697a653ee \
  OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
prepare_slice erh ExtendedRiemannHypothesis 496f3f5c8d6c1e6eabbbbdccc66b1eeece90d519477a00db25fe74515adb46ea \
  9d2eed1d4bcac7a8eac79efe5a8c91cc5b59429bfe6ecfb29d7f51452de5d975 \
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis \
  OAI.NumberTheory.GRH.generalized_riemann_hypothesis

prepare_slice abc SharpHigherABC 7319fafff1c71f0941f6df58ef9e4051dedffd39264968b06f59304ede1b701a \
  1e062d15d089a74a0c8a8f561829717d3e12d998315a97f14e22d026790c3989 \
  OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc

for module in ABC GRH Higher; do
  lean --load-dynlib=./libParse.so -o "$module.olean" "$module.lean"
  echo "Checked $module"
done
for module in RationalHeight RationalSupport RationalFour ExceptionalDirections PolynomialResidue \
    MovingBound RowStrip Applications CriticalAverages SineAverages CurvatureAverages; do
  lean -o "$module.olean" "$module.lean"
  echo "Checked $module"
done
