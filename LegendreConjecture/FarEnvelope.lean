module

public import LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A reciprocal-cube envelope on the `1 / 2048` mesh for the negative tail
of the full kernel at radii at least four. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real

/-- Bound the negative kernel beyond `x ≥ 4` by eighty times the reciprocal-cube
decrement over one mesh step. -/
theorem far_envelope {x u : ℝ} (hx : 4 ≤ x) (hu : x ≤ |u|) :
    -fullKernel u ≤ 80 * (1 / x ^ 3 - 1 / (x + 1 / 2048) ^ 3) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx2 : 16 ≤ x ^ 2 := by
    simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hx 2
  have hu2 : x ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ hx0.le hu 2
  have hπ : 98 / 10 ≤ π ^ 2 := calc
    _ ≤ (3.14 : ℝ) ^ 2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) pi_gt_d2.le 2
  have hgap : 15 / 16 * x ^ 2 ≤ u ^ 2 - 1 := by linarith only [hx2, hu2]
  have hden : 147 / 8 * x ^ 4 ≤ 2 * π ^ 2 * u ^ 2 * (u ^ 2 - 1) := calc
    _ = (2 * (98 / 10) * x ^ 2) * (15 / 16 * x ^ 2) := by ring
    _ ≤ _ := by
      apply mul_le_mul _ hgap (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hπ (by norm_num)) hu2
        (by positivity) (by positivity)
  have hkernel : fullKernel u = (1 - cos (2 * π * u)) / (2 * π ^ 2 * u ^ 2 * (1 - u ^ 2)) :=
    integral_oneSidedKernel_eq u ((by linarith only [hx] : 1 < x).trans_le hu)
  have hy : 0 < x + 1 / 2048 := by positivity
  have hstep : x + 1 / 2048 ≤ (2049 / 2048) * x := by linarith only [hx]
  calc
    -fullKernel u = (1 - cos (2 * π * u)) / (2 * π ^ 2 * u ^ 2 * (u ^ 2 - 1)) := by
      rw [hkernel, show 1 - u ^ 2 = -(u ^ 2 - 1) by ring, mul_neg, div_neg, neg_neg]
    _ ≤ 2 / (147 / 8 * x ^ 4) :=
      div_le_div₀ (by norm_num) (by linarith only [neg_one_le_cos (2 * π * u)])
        (by positivity) hden
    _ = 16 / (147 * x ^ 4) := by
      field_simp
      norm_num
    _ ≤ (240 / 2048) / ((2049 / 2048) ^ 3 * x ^ 4) := by
      simp only [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (240 / 2048) / (x * (x + 1 / 2048) ^ 3) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      calc
        _ ≤ x * ((2049 / 2048) * x) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hstep 3) hx0.le
        _ = _ := by ring
    _ = (240 / 2048 * x ^ 2) / (x ^ 3 * (x + 1 / 2048) ^ 3) := by field_simp
    _ ≤ (80 * ((x + 1 / 2048) ^ 3 - x ^ 3)) / (x ^ 3 * (x + 1 / 2048) ^ 3) :=
      div_le_div_of_nonneg_right (by nlinarith only [hx0]) (by positivity)
    _ = _ := by field_simp

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.far_envelope' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.far_envelope
