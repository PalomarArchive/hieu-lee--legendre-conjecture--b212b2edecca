module

public import LegendreConjecture.ExplicitFormulaError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pairing the contributions of conjugate zeros in the smooth explicit formula. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real

/-- The combined smoothed contribution of a positive-imaginary zero and its conjugate. -/
@[expose] noncomputable def pairedZero (η : ℝ → ℝ) (n : ℕ) (t : ℝ) (z : ℂ) : ℝ := by
  classical
  exact if riemannZeta z = 0 ∧ 0 < z.im then
    2 * zeroMass z * (∫ v in (-1 : ℝ)..1,
      η v * kernel (height n * v) t * cos (z.im * (log (squareCenter n) + v)))
  else 0

private theorem integral_shifted_cos {η : ℝ → ℝ} (hη : SmoothBump η) (n : ℕ) (t a γ : ℝ) :
    (∫ v in (-1 : ℝ)..1, η v * kernel (height n * v) t * cos (γ * (a + v))) =
      cos (γ * a) * ∫ v in (-1 : ℝ)..1, η v * kernel (height n * v) t * cos (γ * v) := by
  let f (v : ℝ) := η v * kernel (height n * v) t
  let g (v : ℝ) := f v * sin (γ * v)
  have hf : Continuous f := by
    have hcont := hη.smooth.continuous
    dsimp only [f, kernel]
    fun_prop
  have hgneg (v : ℝ) : g (-v) = -g v := by
    simp only [g, f, hη.even v, kernel, mul_neg, sinc_neg, sin_neg]
  have hzero : (∫ v in (-1 : ℝ)..1, g v) = 0 := by
    have hsymm : (∫ v in (-1 : ℝ)..1, g v) = ∫ v in (-1 : ℝ)..1, g (-v) := by
      simpa only [neg_neg] using
        (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) g).symm
    simp_rw [hgneg, intervalIntegral.integral_neg] at hsymm
    linarith only [hsymm]
  have hcos : Continuous (fun v : ℝ ↦ cos (γ * a) * (f v * cos (γ * v))) := by fun_prop
  have hsin : Continuous (fun v : ℝ ↦ sin (γ * a) * g v) := by
    dsimp only [g]
    fun_prop
  calc
    _ = ∫ v in (-1 : ℝ)..1, cos (γ * a) * (f v * cos (γ * v)) - sin (γ * a) * g v := by
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only [f, g]
      rw [mul_add, cos_add]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (hcos.intervalIntegrable _ _) (hsin.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hzero, mul_zero, sub_zero]

/-- The paired zero contributions sum absolutely to the normalized smoothed cosine sum. -/
theorem pairedZero_sum {η : ℝ → ℝ} (hη : SmoothBump η) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (pairedZero η n t) ∧
      (∑' z : ℂ, pairedZero η n t z) =
        2 * (softC (cosineDensity η) n (t * height n) / height n) := by
  classical
  have hheight : 0 < height n := by unfold height; positivity
  obtain ⟨_, _, hsoft⟩ := hη.soft_bound
  have hs := (hsoft n (t * height n) (mul_nonneg ht hheight.le)).1
  have hterm : pairedZero η n t =
      fun z ↦ (2 / height n) * softTerm (cosineDensity η) n (t * height n) z := by
    funext z
    rw [pairedZero, softTerm]
    split_ifs
    · rw [integral_shifted_cos hη, softIndicator_cosineDensity hη.smooth.continuous n ht]
      field_simp [hheight.ne']
    · rw [mul_zero]
  have hsum : HasSum (pairedZero η n t)
      (2 * (softC (cosineDensity η) n (t * height n) / height n)) := by
    rw [hterm, softC, ← mul_div_assoc, mul_div_right_comm]
    exact hs.hasSum.mul_left (2 / height n)
  exact ⟨hsum.summable, hsum.tsum_eq⟩

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.pairedZero_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pairedZero_sum
