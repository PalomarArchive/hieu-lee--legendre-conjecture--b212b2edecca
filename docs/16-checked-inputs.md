# What the Lean proofs use

The default project and the upstream proof replay have different toolchains. An axiom audit only reports the constants a proof uses. It cannot turn an implication into a proof of its premise.

## Two checks

Run the following commands from the repository root on Linux.

```sh
lake --wfail build
bash scripts/verify_openai_inputs.sh
```

The default build uses Lean 4.36.0. It checks the local reductions and the finite certificates. The second command reuses the arithmetic, half-plane and moving-window modules on Lean 4.34.1 with [the upstream Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Changes to core definitions, including the recursor for `Decidable`, prevent direct reuse of the older proof terms with the new definitions.

The replay needs Elan, Git, curl, flock, sha256sum, Python 3 and either zstd or Python 3.14's compression.zstd. It uses the export reader from the installed 4.36.0 sources, compiled under 4.34.1. The optional Python package orjson speeds up the dependency pass. Keep space for a second toolchain, Mathlib and its build cache, and both expanded exports. Set `LEGENDRE_INPUT_CACHE` to a directory on disk to place `checked-inputs` there instead of under `.lake`. Use `LEAN_NUM_THREADS=1` to limit parallelism on small machines.

The [replay driver](../scripts/verify_openai_inputs.sh) pins the SHA-256 digests of the **solution** exports published with Andrew Sutherland's [abc](https://math.mit.edu/~drew/abc/) and [ERH](https://math.mit.edu/~drew/erh/) checks of [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). The Comparator challenge files contain statements with placeholders and are never used as proofs. The [slicer](../scripts/upstreams/checked/slice_export.py) follows expression dependencies back to declarations available in Mathlib. The [Lean importer](../scripts/upstreams/checked/Replay.lean) submits the remaining declarations to the kernel with checking enabled. Lean normally strips private module prefixes in its lookup table. To prevent name collisions when flattening the original modules, the slicer moves the private OAI names under a fresh root and preserves their paths. The driver verifies the resulting slices against fixed digests and reuses them on later runs. Each replay rejects new axioms and unsafe or partial constants. The final declarations have explicit local types and guarded axiom reports.

## Results checked by the second command

| Source | Result |
| --- | --- |
| [ABC.lean](../scripts/upstreams/checked/ABC.lean) | Classical abc yields integer inequalities for the rational exponents $9/8$ and $84/83$. The first gives a constant for the ninth-power distance bound. The second shows that for all sufficiently large $n$, the open interval $(n^2,(n+1)^2)$ contains at most two proper prime powers. |
| [GRH.lean](../scripts/upstreams/checked/GRH.lean) | Classical RH, zeta nonvanishing for $\Re s>1/2$ and $\Re s>7/8$, and Dirichlet nonvanishing to the right of $1/2$ with the principal pole excluded. At each zeta zero $z$ with $\Im z>0$, the real part of $x^{z-1/2}$ for $x>0$ equals the cosine used in the one-sided sum. The argument transfers primitive nonvanishing to all conductors by controlling the omitted Euler factors. |
| [Applications.lean](../scripts/upstreams/checked/Applications.lean) | The full weighted zero sum has the normalized complex-power representation, including multiplicities and boundary indicators. The moving-window criterion uses the abc constant directly. Its remaining premises are a finite prefix and a window witness at every later anchor. |

These results use the same [integer conversion](../LegendreConjecture/AbcSpecialization.lean), [distance argument](../LegendreConjecture/PronicPowerDistance.lean), [power count](../LegendreConjecture/PowerFilterCount.lean) and [half-plane argument](../LegendreConjecture/ZetaHalfPlane.lean) as the default project. The replay compiles these results into Lean 4.34.1 modules, with GRH importing ABC to share the common proof dependencies. The default build retains the general implication forms. It does not import a 4.34.1 object file. The full Dedekind zeta theorem is unnecessary for these applications.

## What is still external

The following are separate research routes. In particular, proving a statement of the form “if a gap estimate holds then Legendre follows” does not require the gap estimate to hold. The project cannot yet assert the consequent independently.

| Route | Missing step for an unconditional application |
| --- | --- |
| [One-sided cutoffs](../LegendreConjecture/OneSidedZeros.lean) | The explicit-formula error, mean square, aggregate low-cutoff error and small exceptional measure at every sufficiently large anchor. A full finite-to-infinite join also needs effective cutoffs. |
| [Moving windows](../LegendreConjecture/MovingWindowCriterion.lean) | An explicit-formula inequality, a bound for each weighted row, and a strict witness window at every remaining anchor. An existential abc constant alone gives no numeric start. |
| [Cosine criterion](../LegendreConjecture/ExactCosineCriterion.lean) and [rank](../LegendreConjecture/PrimeCountFromSamples.lean) | The specialized explicit formula or sample identities. After that transfer the strict comparison is equivalent to prime existence. |
| [Integer sampling](15-integer-sampling.md) and [alignment](14-alignment-orbits.md) | The written Fourier, zero-count, sieve and asymptotic estimates remain outside Lean. Numerical agreement on a finite table supplies no uniform error theorem. |
| [Moving forms](../LegendreConjecture/MovingRadicalRows.lean) | A three-shift radical lower bound with controlled dependence on the shifts. This has a different statement from classical abc. |
| [Frontier map](08-frontier.md) | Independent short-interval and gap estimates, the larger Oppermann and square-prefix certificates, and the Chen and Campbell bounds. The local prefixes remain 4096 square intervals and 256 pairs of pronic halves. |
| [Gap mass](../LegendreConjecture/UnconditionalPrimeGapRecord.lean), [Fourier certificates](../LegendreConjecture/WorldRecordFourier.lean) and [zeta derivative](../LegendreConjecture/ZetaPrimeTrap.lean) | The numerical and algebraic checks do not include the full analytic transfers in the accompanying papers. In particular the large-values estimates, dyadic gap-mass input and small-zero-gap inputs require separate proofs. |

The [Legendre statement](../LegendreConjecture/Basic.lean) itself remains open here. No separate conjecture is needed just to state or check its equivalences.
