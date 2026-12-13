module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A lower bound for the normalized zeta function on the line `Re s = 4`. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex

/-- The normalized zeta function has norm at least `1/2` when `Re s = 4`. -/
theorem zeta_center_lower {s : ℂ} (hs : s.re = 4) :
    (1 / 2 : ℝ) ≤ ‖2 * (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s‖ := by
  have hre : 1 < s.re := by rw [hs]; norm_num
  let f (n : ℕ) : ℂ := 1 / (n + 1 : ℂ) ^ s
  have hsum : Summable f := by
    simpa only [f, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hre)
  have htail : Summable fun n : ℕ => f (n + 1) := (summable_nat_add_iff 1).2 hsum
  have hzeta : riemannZeta s = 1 + ∑' n : ℕ, f (n + 1) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    simpa only [f, Nat.cast_zero, zero_add, one_cpow, div_one] using hsum.tsum_eq_zero_add
  have hterm (n : ℕ) : ‖f (n + 1)‖ ≤ (1 / 2 : ℝ) / (n + 1) - (1 / 2 : ℝ) / (n + 2) := by
    have hpos : 0 < n + 1 + 1 := by positivity
    change ‖1 / ((↑(n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ _
    rw [norm_div, norm_one, ← Nat.cast_one (R := ℂ), ← Nat.cast_add,
      norm_natCast_cpow_of_pos hpos, hs, Real.rpow_ofNat, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      add_assoc, one_add_one_eq_two]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    field_simp
    nlinarith [sq_nonneg (n : ℝ), pow_nonneg hn 3, pow_nonneg hn 4, pow_nonneg hn 5]
  have htail_bound : ‖∑' n : ℕ, f (n + 1)‖ ≤ 1 / 2 := by
    refine (norm_tsum_le_tsum_norm htail.norm).trans ?_
    refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun N => ?_
    calc
      _ ≤ ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) / (n + 1) - (1 / 2 : ℝ) / (n + 2)) :=
        Finset.sum_le_sum fun n _ => hterm n
      _ = 1 / 2 - (1 / 2 : ℝ) / (N + 1) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, Nat.cast_zero,
          zero_add, div_one] using Finset.sum_range_sub' (fun n : ℕ => (1 / 2 : ℝ) / (n + 1)) N
      _ ≤ _ := sub_le_self _ (by positivity)
  have hzeta_norm : (1 / 2 : ℝ) ≤ ‖riemannZeta s‖ := by
    rw [hzeta]
    have h := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, f (n + 1)))
    simp only [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hpow : ‖2 * (2 : ℂ) ^ (-s)‖ = 1 / 8 := by
    rw [norm_mul, Complex.norm_two, ← ofReal_ofNat,
      norm_cpow_eq_rpow_re_of_pos (by norm_num), neg_re, hs, Real.rpow_neg (by norm_num),
      Real.rpow_ofNat]
    norm_num
  have hfactor : (7 / 8 : ℝ) ≤ ‖1 - 2 * (2 : ℂ) ^ (-s)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (2 * (2 : ℂ) ^ (-s))
    rw [norm_one, hpow] at h
    linarith
  calc
    (1 / 2 : ℝ) ≤ 2 * (7 / 8) * (1 / 2) := by norm_num
    _ ≤ ‖(2 : ℂ)‖ * ‖1 - 2 * (2 : ℂ) ^ (-s)‖ * ‖riemannZeta s‖ := by
      rw [Complex.norm_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hfactor (by norm_num)) hzeta_norm
        (by norm_num) (by positivity)
    _ = _ := by simp only [norm_mul]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeta_center_lower' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeta_center_lower
