module

public import LegendreConjecture.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith

/-! Recovering primes between consecutive squares from approximate von Mangoldt samples. -/

public section

namespace LegendreConjecture.IntegerSampling

open ArithmeticFunction

private theorem vonMangoldt_le_half_log_of_not_prime {m : ℕ} (hm : 2 ≤ m)
    (hnp : ¬ m.Prime) :
    vonMangoldt m ≤ Real.log m / 2 := by
  by_cases hpow : IsPrimePow m
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).1 hpow
    have hk₂ : 2 ≤ k := by
      by_contra! h
      have : k = 1 := by omega
      exact hnp (by simpa [this] using hp)
    rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
    have hk₂_real : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk₂
    linarith [mul_le_mul_of_nonneg_right hk₂_real (Real.log_natCast_nonneg p)]
  · rw [vonMangoldt_eq_zero_iff.2 hpow]
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 (by omega))) (by norm_num)

/-- A sample within one quarter of `log m` of the von Mangoldt value exceeds
three quarters of `log m` exactly when `m` is prime. -/
theorem sample_gt_threshold_iff_prime {m : ℕ} (hm : 2 ≤ m) {D : ℝ}
    (hD : |D - vonMangoldt m| < Real.log m / 4) :
    3 * Real.log m / 4 < D ↔ m.Prime := by
  have herror := abs_lt.mp hD
  constructor
  · intro h
    by_contra hnp
    linarith [herror.2, vonMangoldt_le_half_log_of_not_prime hm hnp]
  · intro hp
    rw [vonMangoldt_apply_prime hp] at herror
    linarith [herror.1]

/-- Applying the sample threshold throughout an open square interval recovers its primes. -/
theorem filter_sample_gt_threshold_eq_primesBetweenSquares {n : ℕ} (hn : 1 ≤ n)
    {D : ℕ → ℝ}
    (hD : ∀ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2),
      |D m - vonMangoldt m| < Real.log m / 4) :
    (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m : ℕ ↦ 3 * Real.log m / 4 < D m) =
      primesBetweenSquares n := by
  rw [primesBetweenSquares]
  apply Finset.filter_congr
  intro m hm
  have hlo := (Finset.mem_Ioo.1 hm).1
  have hsq : 1 ≤ n ^ 2 := hn.trans (Nat.le_self_pow (by decide) n)
  exact sample_gt_threshold_iff_prime (by omega) (hD m hm)

end LegendreConjecture.IntegerSampling

/-- info: 'LegendreConjecture.IntegerSampling.sample_gt_threshold_iff_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.sample_gt_threshold_iff_prime

/-- info: 'LegendreConjecture.IntegerSampling.filter_sample_gt_threshold_eq_primesBetweenSquares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.filter_sample_gt_threshold_eq_primesBetweenSquares
