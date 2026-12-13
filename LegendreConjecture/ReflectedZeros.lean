module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Reflection of nonreal Riemann zeta zeros and their analytic multiplicities. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Filter
open scoped Topology

private theorem compare_completed_zeta {s : ℂ} (hi : s.im ≠ 0) :
    (riemannZeta s = 0 ↔ completedRiemannZeta s = 0) ∧
      analyticOrderAt riemannZeta s = analyticOrderAt completedRiemannZeta s := by
  have hnear : ∀ᶠ w in 𝓝 s, w.im ≠ 0 := continuous_im.continuousAt.eventually_ne hi
  have hfactor : riemannZeta =ᶠ[𝓝 s] fun w ↦ completedRiemannZeta w * (Gammaℝ w)⁻¹ := by
    filter_upwards [hnear] with w hw
    rw [riemannZeta_def_of_ne_zero (by rintro rfl; exact hw rfl), div_eq_mul_inv]
  have hgamma : Gammaℝ s ≠ 0 := by
    intro h
    obtain ⟨n, rfl⟩ := Gammaℝ_eq_zero_iff.mp h
    simp [mul_im] at hi
  refine ⟨by simp [hfactor.eq_of_nhds, mul_eq_zero, hgamma], ?_⟩
  have hc : AnalyticAt ℂ completedRiemannZeta s := by
    refine DifferentiableOn.analyticAt (s := {w | w.im ≠ 0}) (fun w hw ↦ ?_) hnear
    exact (differentiableAt_completedZeta (by rintro rfl; exact hw rfl)
      (by rintro rfl; exact hw rfl)).differentiableWithinAt
  have hg := differentiable_Gammaℝ_inv.analyticAt s
  rw [analyticOrderAt_congr hfactor, ← Pi.mul_def, analyticOrderAt_mul hc hg,
    hg.analyticOrderAt_eq_zero.mpr (inv_ne_zero hgamma), add_zero]

/-- The reflection `z ↦ 1 - z` preserves nonreal zeta zeros and their multiplicities. -/
theorem reflected_zero {z : ℂ} (hz : riemannZeta z = 0) (hi : z.im ≠ 0) :
    riemannZeta (1 - z) = 0 ∧ analyticOrderNatAt riemannZeta (1 - z) =
      analyticOrderNatAt riemannZeta z := by
  have hi' : (1 - z).im ≠ 0 := by simpa using hi
  obtain ⟨hzero, horder⟩ := compare_completed_zeta hi
  obtain ⟨hzero', horder'⟩ := compare_completed_zeta hi'
  refine ⟨hzero'.mpr ((completedRiemannZeta_one_sub z).trans (hzero.mp hz)), ?_⟩
  have hd : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  have hcomp : analyticOrderAt (completedRiemannZeta ∘ (1 - ·)) z =
      analyticOrderAt completedRiemannZeta (1 - z) :=
    analyticOrderAt_comp_of_deriv_ne_zero (analyticAt_const.sub analyticAt_id) (by simp [hd.deriv])
  have hreflect : completedRiemannZeta ∘ (1 - ·) =ᶠ[𝓝 z] completedRiemannZeta :=
    Eventually.of_forall completedRiemannZeta_one_sub
  unfold analyticOrderNatAt
  rw [horder', ← hcomp, analyticOrderAt_congr hreflect, horder]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.reflected_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.reflected_zero
