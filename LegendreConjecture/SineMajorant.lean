module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A polynomial majorant for the sine on the nonnegative half-unit interval. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real intervalIntegral

private theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := integral_mono_on (μ := MeasureTheory.volume)
    (f := fun y : ℝ => y - y ^ 3 / 6) (g := sin) hx
    (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_sin.intervalIntegrable _ _)
    (fun _ hy => sin_ge_sub_cube hy.1)
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [integral_sub, integral_div, integral_id, integral_pow, integral_sin, cos_zero] at h
  norm_num at h
  linarith only [h]

private theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := integral_mono_on (μ := MeasureTheory.volume)
    (f := cos) (g := fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24) hx
    (continuous_cos.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun _ hy => cos_le_quartic hy.1)
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [integral_add, integral_sub, integral_div, integral_one, integral_pow, integral_cos, sin_zero]
    at h
  norm_num at h
  linarith only [h]

/-- A quartic correction to the linear upper bound for `|sin (π * t)|` on `[0, 1 / 2]`. -/
theorem sine_majorant {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    |sin (π * t)| ≤ π * t * (1 - (164 / 100) * t ^ 2 + (82 / 100) * t ^ 4) := by
  have hx : 0 ≤ π * t := mul_nonneg pi_pos.le ht
  have hxπ : π * t ≤ π := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show t ≤ 1 by linarith only [ht'])
      pi_pos.le
  have hπ2 : (164 : ℝ) / 100 ≤ π ^ 2 / 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14) pi_gt_d2.le 2
    linarith only [h]
  have hπ4 : π ^ 4 / 120 ≤ (82 : ℝ) / 100 := by
    have h := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 4
    linarith only [h]
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx hxπ)]
  calc
    sin (π * t) ≤ π * t - (π * t) ^ 3 / 6 + (π * t) ^ 5 / 120 := sin_le_quintic hx
    _ = π * t * (1 - (π ^ 2 / 6) * t ^ 2 + (π ^ 4 / 120) * t ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_right hπ2 (sq_nonneg t)) 1)
        (mul_le_mul_of_nonneg_right hπ4 (pow_nonneg ht 4))) hx

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.sine_majorant' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sine_majorant
