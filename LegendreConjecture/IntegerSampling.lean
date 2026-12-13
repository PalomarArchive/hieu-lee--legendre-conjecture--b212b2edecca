module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Bounds for sinc kernels at logarithmic offsets from integer samples. -/

public section

namespace LegendreConjecture.IntegerSampling

private theorem mul_exp_log_sub_one {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (m : ℝ) * (Real.exp (Real.log ((k : ℝ) / m)) - 1) = (k : ℝ) - m := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Real.exp_log (div_pos (Nat.cast_pos.mpr hk) hm'), mul_sub,
    mul_div_cancel₀ _ hm'.ne', mul_one]

theorem mul_log_ne_zero {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hne : k ≠ m) :
    (m : ℝ) * Real.log ((k : ℝ) / m) ≠ 0 := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine mul_ne_zero hm'.ne' (Real.log_ne_zero_of_pos_of_ne_one
    (div_pos (Nat.cast_pos.mpr hk) hm') ?_)
  exact fun h ↦ hne (Nat.cast_injective ((div_eq_one_iff_eq hm'.ne').mp h))

/-- For a logarithmic offset of size at most one, the scaled offset is at least
half the distance between the integer samples. -/
theorem abs_sub_div_two_le_abs_mul_log {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hz : |Real.log ((k : ℝ) / m)| ≤ 1) :
    |(k : ℝ) - m| / 2 ≤ |(m : ℝ) * Real.log ((k : ℝ) / m)| := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [← mul_exp_log_sub_one hm hk, abs_mul, abs_mul, abs_of_pos hm']
  apply (div_le_iff₀ (zero_lt_two (α := ℝ))).2
  calc
    (m : ℝ) * |Real.exp (Real.log ((k : ℝ) / m)) - 1| ≤
        (m : ℝ) * (2 * |Real.log ((k : ℝ) / m)|) :=
      mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le hz) hm'.le
    _ = (m : ℝ) * |Real.log ((k : ℝ) / m)| * 2 := by ring

/-- At a distinct integer sample, the quadratic error in the logarithmic offset
controls the sinc kernel at the scaled offset. -/
theorem abs_sinc_pi_mul_log_le {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hne : k ≠ m)
    (hz : |Real.log ((k : ℝ) / m)| ≤ 1) :
    let v := (m : ℝ) * Real.log ((k : ℝ) / m)
    |Real.sinc (Real.pi * v)| ≤ |v| / m := by
  intro v
  let z := Real.log ((k : ℝ) / m)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hv : v ≠ 0 := mul_log_ne_zero hm hk hne
  have hsin : Real.sin (Real.pi * ((k : ℝ) - m)) = 0 := by
    simpa only [Int.cast_sub, Int.cast_natCast, mul_comm Real.pi] using
      Real.sin_int_mul_pi ((k : ℤ) - (m : ℤ))
  have hnear : |(k : ℝ) - m - v| ≤ (m : ℝ) * z ^ 2 := by
    rw [show (k : ℝ) - m - v = (m : ℝ) * (Real.exp z - 1 - z) by
      rw [mul_sub, mul_exp_log_sub_one hm hk]]
    rw [abs_mul, abs_of_pos hm']
    exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hz) hm'.le
  have hphase := Real.abs_sin_sub_sin_le (Real.pi * ((k : ℝ) - m)) (Real.pi * v)
  rw [hsin, zero_sub, abs_neg, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at hphase
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hv), abs_div, abs_mul,
    abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr hv))).2
  calc
    |Real.sin (Real.pi * v)| ≤ Real.pi * |(k : ℝ) - m - v| := hphase
    _ ≤ Real.pi * ((m : ℝ) * z ^ 2) := mul_le_mul_of_nonneg_left hnear Real.pi_pos.le
    _ = |v| / m * (Real.pi * |v|) := by
      have habsv : |v| = (m : ℝ) * |z| := by
        change |(m : ℝ) * z| = _
        rw [abs_mul, abs_of_pos hm']
      rw [habsv, mul_div_cancel_left₀ _ hm'.ne', ← sq_abs z]
      ring

/-- A fourth power of a second sinc kernel gives cubic decay in the scaled offset. -/
theorem abs_sinc_pi_mul_log_mul_sinc_pow_four_le {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hne : k ≠ m) (hz : |Real.log ((k : ℝ) / m)| ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    let v := (m : ℝ) * Real.log ((k : ℝ) / m)
    |Real.sinc (Real.pi * v) * Real.sinc (a * v) ^ 4| ≤ 1 / ((m : ℝ) * a ^ 4 * |v| ^ 3) := by
  intro v
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hv : v ≠ 0 := mul_log_ne_zero hm hk hne
  have habsv : 0 < |v| := abs_pos.mpr hv
  have hsinc : |Real.sinc (a * v)| ≤ 1 / (a * |v|) := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hv), abs_div, abs_mul, abs_of_pos ha]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (mul_pos ha habsv).le
  rw [abs_mul, abs_pow]
  calc
    |Real.sinc (Real.pi * v)| * |Real.sinc (a * v)| ^ 4 ≤ |v| / m * (1 / (a * |v|)) ^ 4 :=
      mul_le_mul (abs_sinc_pi_mul_log_le hm hk hne hz)
        (pow_le_pow_left₀ (abs_nonneg _) hsinc 4)
        (pow_nonneg (abs_nonneg _) _) (div_nonneg habsv.le hm'.le)
    _ = 1 / ((m : ℝ) * a ^ 4 * |v| ^ 3) := by
      field_simp [hm'.ne', ha.ne', habsv.ne']

end LegendreConjecture.IntegerSampling

/-- info: 'LegendreConjecture.IntegerSampling.abs_sub_div_two_le_abs_mul_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.abs_sub_div_two_le_abs_mul_log

/-- info: 'LegendreConjecture.IntegerSampling.abs_sinc_pi_mul_log_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.abs_sinc_pi_mul_log_le

/-- info: 'LegendreConjecture.IntegerSampling.abs_sinc_pi_mul_log_mul_sinc_pow_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.abs_sinc_pi_mul_log_mul_sinc_pow_four_le
