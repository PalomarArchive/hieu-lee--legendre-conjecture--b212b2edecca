module

public import LegendreConjecture.LogTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rapid decay of the logarithmic transform in the half-plane `re s ≤ 2`. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Set
open scoped ContDiff Topology

private theorem logTransform_deriv {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (s : ℂ) :
    logTransform (deriv F) s = -(s - 1 / 2) * logTransform F s := by
  let a : ℂ := s - 1 / 2
  let E (y : ℝ) := Complex.exp (a * (y : ℂ))
  have hE (y : ℝ) : HasDerivAt E (a * E y) y := by
    have hlinear : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a y := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul a
    simpa only [E, mul_comm (Complex.exp _) a] using hlinear.cexp
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun y ↦ (hE y).continuousAt
  have hFc : Continuous F := hf.continuous
  have hDc : Continuous (deriv F) := hf.continuous_deriv (by simp)
  have hcF : HasCompactSupport (fun y : ℝ ↦ E y * (F y : ℂ)) :=
    (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left
  have hcD : HasCompactSupport (fun y : ℝ ↦ E y * ((deriv F y : ℝ) : ℂ)) :=
    (hc.deriv.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left (f := E)
  have hED : Continuous (fun y : ℝ ↦ E y * ((deriv F y : ℝ) : ℂ)) := by fun_prop
  have hEF : Continuous (fun y : ℝ ↦ E y * (F y : ℂ)) := by fun_prop
  have hID : Integrable (fun y : ℝ ↦ E y * ((deriv F y : ℝ) : ℂ)) :=
    hED.integrable_of_hasCompactSupport hcD
  have hIF : Integrable (fun y : ℝ ↦ (a * E y) * (F y : ℂ)) := by
    simpa only [mul_assoc] using (hEF.integrable_of_hasCompactSupport hcF).const_mul a
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hcF
  have hBot : Tendsto (fun y : ℝ ↦ E y * (F y : ℂ)) atBot (𝓝 0) :=
    (hcF.filter_mono atBot_le_cocompact).tendsto
  have hTop : Tendsto (fun y : ℝ ↦ E y * (F y : ℂ)) atTop (𝓝 0) :=
    (hcF.filter_mono atTop_le_cocompact).tendsto
  calc
    logTransform (deriv F) s = 0 - 0 - ∫ y : ℝ, (a * E y) * (F y : ℂ) :=
      integral_mul_deriv_eq_deriv_mul (fun y _ ↦ hE y)
        (fun y _ ↦ ((hf.differentiable (by simp) y).hasDerivAt).ofReal_comp)
        hID hIF hBot hTop
    _ = -(s - 1 / 2) * logTransform F s := by
      simp only [sub_zero, zero_sub, mul_assoc, integral_const_mul, neg_mul]
      rfl

/-- The logarithmic transform of a smooth compactly supported function vanishing on `Iic 0`
decays faster than every inverse power on `re s ≤ 2`. -/
theorem logTransform_decay {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hs : ∀ y, y ≤ 0 → F y = 0) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ≤ 2 → (1 + ‖s - 2‖) ^ k * ‖logTransform F s‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    let g (y : ℝ) := Real.exp (3 / 2 * y) * |F y|
    have hFc : Continuous F := hf.continuous
    have hg : Integrable g :=
      (show Continuous g by unfold g; fun_prop).integrable_of_hasCompactSupport hc.abs.mul_left
    have hg_nonneg (y : ℝ) : 0 ≤ g y := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    refine ⟨(∫ y, g y) + 1, ?_, fun s hsr ↦ ?_⟩
    · exact add_pos_of_nonneg_of_pos (integral_nonneg hg_nonneg) zero_lt_one
    simp only [pow_zero, one_mul, logTransform]
    refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun y ↦ ?_)).trans
      (le_add_of_nonneg_right zero_le_one)
    by_cases hy : y ≤ 0
    · simp [g, hs y hy]
    · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.sub_re, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (lt_of_not_ge hy))
  | succ k ih =>
    have hDf : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hf).2
    have hDs (y : ℝ) (hy : y ≤ 0) : deriv F y = 0 := by
      have hzero : HasDerivWithinAt F 0 (Iic y) y :=
        (hasDerivWithinAt_const y (Iic y) (0 : ℝ)).congr_of_mem
          (fun z hz ↦ hs z (le_trans hz hy)) self_mem_Iic
      have hUnique := uniqueDiffWithinAt_Iic y
      have hderiv : HasDerivWithinAt F (deriv F y) (Iic y) y :=
        (hf.differentiable (by simp) y).hasDerivAt.hasDerivWithinAt
      rw [← hderiv.derivWithin hUnique, hzero.derivWithin hUnique]
    obtain ⟨C, hC, hboundF⟩ := ih hf hc hs
    obtain ⟨D, hD, hboundD⟩ := ih hDf hc.deriv hDs
    refine ⟨3 * C + D, by linarith, fun s hsr ↦ ?_⟩
    have hshift : 1 + ‖s - 2‖ ≤ 3 + ‖s - 1 / 2‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub s (1 / 2) 2
      have hconst : ‖(1 / 2 : ℂ) - 2‖ = 3 / 2 := by
        rw [show (1 / 2 : ℂ) - 2 = ((-(3 / 2) : ℝ) : ℂ) by norm_num,
          Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [hconst] at h
      linarith
    have hnorm : ‖logTransform (deriv F) s‖ = ‖s - 1 / 2‖ * ‖logTransform F s‖ := by
      rw [logTransform_deriv hf hc, norm_mul, norm_neg]
    calc
      (1 + ‖s - 2‖) ^ (k + 1) * ‖logTransform F s‖ =
          (1 + ‖s - 2‖) * ((1 + ‖s - 2‖) ^ k * ‖logTransform F s‖) := by ring
      _ ≤ (3 + ‖s - 1 / 2‖) * ((1 + ‖s - 2‖) ^ k * ‖logTransform F s‖) :=
        mul_le_mul_of_nonneg_right hshift (by positivity)
      _ = 3 * ((1 + ‖s - 2‖) ^ k * ‖logTransform F s‖) +
          (1 + ‖s - 2‖) ^ k * ‖logTransform (deriv F) s‖ := by rw [hnorm]; ring
      _ ≤ 3 * C + D := add_le_add (mul_le_mul_of_nonneg_left (hboundF s hsr) (by norm_num))
        (hboundD s hsr)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.logTransform_decay' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.logTransform_decay
