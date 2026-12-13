module

public import LegendreConjecture.OneSidedZeros
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantitative exterior bound for the one-sided kernel away from integers. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real

/-- The exterior kernel is uniformly negative up to height `H` when `u` stays away from integers. -/
theorem exterior_kernel_le {u H : ℝ} (hu : 1 < |u|) (hH : |u| ≤ H)
    (hfar : ∀ k : ℤ, 1 / 2000000 ≤ |u - k|) :
    fullKernel u ≤ -(1 / (100000000000000 * H ^ 4)) := by
  let x := u - (round u : ℝ)
  have hx : (1 : ℝ) / 2000000 ≤ |x| := hfar (round u)
  have hangle : π * |x| ≤ π / 2 := by
    calc
      π * |x| ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sub_round u) pi_pos.le
      _ = π / 2 := by ring
  have hsin : 2 * |x| ≤ sin (π * |x|) := by
    have h := mul_le_sin (by positivity) hangle
    rwa [← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at h
  have hcos : cos (2 * π * u) = cos (2 * (π * |x|)) := by
    calc
      cos (2 * π * u) = cos (2 * π * x) := by
        simp only [x, mul_sub, mul_comm (2 * π) (round u : ℝ), cos_sub_int_mul_two_pi]
      _ = cos |2 * π * x| := by rw [cos_abs]
      _ = cos (2 * (π * |x|)) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * π by positivity), mul_assoc]
  have hgap : 8 * |x| ^ 2 ≤ 1 - cos (2 * π * u) := by
    rw [hcos, cos_two_mul_eq_one_sub]
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |x|) hsin 2]
  have hnum : (32 : ℝ) / 100000000000000 ≤ 1 - cos (2 * π * u) := by
    nlinarith only [hgap, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2000000) hx 2]
  have hu_sq : 1 < u ^ 2 := (one_lt_sq_iff_one_lt_abs u).2 hu
  have hH_pos : 0 < H := (zero_lt_one.trans hu).trans_le hH
  have huH : u ^ 2 ≤ H ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hH 2
  let D := 2 * π ^ 2 * u ^ 2 * (u ^ 2 - 1)
  have hD_pos : 0 < D :=
    mul_pos (mul_pos (by positivity) (zero_lt_one.trans hu_sq)) (sub_pos.mpr hu_sq)
  have hD : D ≤ 32 * H ^ 4 := by
    have hpi : π ^ 2 ≤ 16 := calc
      π ^ 2 ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2
      _ = 16 := by norm_num
    calc
      D ≤ 2 * 16 * H ^ 2 * H ^ 2 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpi (by norm_num)) huH
          (sq_nonneg u) (by norm_num)) (by linarith only [huH]) (sub_nonneg.mpr hu_sq.le)
          (by positivity)
      _ = 32 * H ^ 4 := by ring
  have hkernel : fullKernel u = (1 - cos (2 * π * u)) / (2 * π ^ 2 * u ^ 2 * (1 - u ^ 2)) :=
    integral_oneSidedKernel_eq u hu
  rw [hkernel, show 1 - u ^ 2 = -(u ^ 2 - 1) by ring, mul_neg, div_neg]
  apply neg_le_neg
  change 1 / (100000000000000 * H ^ 4) ≤ (1 - cos (2 * π * u)) / D
  apply (div_le_div_iff₀ (by positivity) hD_pos).2
  rw [one_mul]
  calc
    D ≤ 32 * H ^ 4 := hD
    _ = (32 / 100000000000000) * (100000000000000 * H ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by positivity)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.exterior_kernel_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exterior_kernel_le
