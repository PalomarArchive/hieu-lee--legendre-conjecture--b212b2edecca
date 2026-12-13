module

public import LegendreConjecture.ZetaCircles
import LegendreConjecture.TangentLimit
import LegendreConjecture.ZetaCircleBound
import LegendreConjecture.ResidueSummability

/-! The positive-log-axis explicit formula. The contour integral has two limits:
the vertical integral of the Dirichlet series and the sum of its residues. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real
open scoped ContDiff

/-- Guinand–Weil for real smooth compactly supported tests vanishing on the
nonpositive half-line. The sum includes the pole at one with sign +1 and all
zeros with sign minus their analytic orders, including the negative even integers. -/
theorem guinand_weil {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hs : ∀ y, y ≤ 0 → F y = 0) :
    HasSum (realResidue (logTransform F))
      (∑' m : ℕ, ArithmeticFunction.vonMangoldt m / sqrt m * F (log m)) := by
  obtain ⟨A,ha,hg⟩ := regular_zeta_growth
  have hsum := summable_realResidue ha hg hf hc hs
  obtain ⟨D,R,hd,hr,hclear,hb⟩ := good_circles
  have hreg : ∀ᶠ j in atTop, clearCircle (R j) := Eventually.of_forall hclear
  have hres := circularValue_limit hf.continuous hc hsum.hasSum hr hreg
  have hline := tangent_limit hf hc hs hr hreg hd (Eventually.of_forall hb)
  rw [(vertical_test hf hc).2] at hline
  apply hsum.hasSum_iff.mpr
  exact tendsto_nhds_unique hres (Complex.continuous_re.continuousAt.tendsto.comp hline)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.guinand_weil' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.guinand_weil
