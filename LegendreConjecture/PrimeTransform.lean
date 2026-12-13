module

public import LegendreConjecture.VerticalInversion
public import LegendreConjecture.LogTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The integral on the line of absolute convergence for a real log test. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real MeasureTheory
open scoped ContDiff FourierTransform

def verticalPointTwo (u : ℝ) : ℂ := 2 - (2 * π * u : ℝ) * Complex.I

def zetaIntegrand (F : ℝ → ℝ) (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s * logTransform F s

private theorem exp_log_scale {m : ℕ} (hm : 0 < m) :
    exp (3 / 2 * log m) = (m : ℝ)^2 / sqrt m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [show 3 / 2 * log m = (log m + log m) - log (sqrt m) by
    rw [log_sqrt hm'.le]; ring, exp_sub, exp_add, exp_log hm', exp_log (sqrt_pos.mpr hm'), sq]

/-- The negative logarithmic derivative on the line of real part two
recovers the prime-power distribution on the log axis. -/
theorem vertical_test {F : ℝ → ℝ} (hs : ContDiff ℝ ∞ F) (hF : HasCompactSupport F) :
    Integrable (fun u ↦ zetaIntegrand F (verticalPointTwo u)) ∧
      (∫ u : ℝ, zetaIntegrand F (verticalPointTwo u)) =
        ((∑' m : ℕ, ArithmeticFunction.vonMangoldt m / sqrt m * F (log m) : ℝ) : ℂ) := by
  let f (y : ℝ) : ℂ := ↑(exp (3 / 2 * y) * F y)
  have hf : ContDiff ℝ ∞ f := by
    refine Complex.ofRealCLM.contDiff.comp (f := fun y ↦ exp (3 / 2 * y) * F y) ?_
    fun_prop
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.intro hF ?_
    intro x hx
    simp [f, image_eq_zero_of_notMem_tsupport hx]
  have heq : (fun u ↦ zetaIntegrand F (verticalPointTwo u)) = fun u : ℝ ↦
      𝓕 f u * (-deriv riemannZeta (verticalPointTwo u) / riemannZeta (verticalPointTwo u)) := by
    funext u
    rw [zetaIntegrand, verticalPointTwo, logTransform_vertical, mul_comm]
  rw [heq]
  refine ⟨vertical_inversion_integrable f hf hc, ?_⟩
  unfold verticalPointTwo
  rw [vertical_inversion f hf hc, Complex.ofReal_tsum]
  apply tsum_congr
  intro m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  simp only [f, exp_log_scale (Nat.pos_of_ne_zero hm)]
  push_cast
  field_simp

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.vertical_test' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.vertical_test
