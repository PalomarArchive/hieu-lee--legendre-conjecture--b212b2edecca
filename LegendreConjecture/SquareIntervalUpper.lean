module

public import LegendreConjecture.IntervalSieve
public import LegendreConjecture.IntervalUpperSieve
public import LegendreConjecture.PrimeCounts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Prime counts on single square intervals and dyadic blocks. -/

public section

namespace LegendreConjecture

open Finset

/-- Uniform upper bound for the prime count in every sufficiently large square interval. -/
theorem eventually_card_primesBetweenSquares_mul_log_le {c : ℝ} (hc : 8 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, (primesBetweenSquares n).card * Real.log n ≤ c * n := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (64 / (c - 8))
  filter_upwards [hlog, Filter.eventually_ge_atTop 1] with n hn hn1
  let G := squarefreeHarmonic n.sqrt
  have hG := four_mul_squarefreeHarmonic_sqrt n
  change Real.log n ≤ 4 * G at hG
  change 64 / (c - 8) ≤ Real.log n at hn
  have hδ : 0 < c - 8 := sub_pos.mpr hc
  have hpG : 0 < G := by linarith [show 0 < (64:ℝ) / (c - 8) by positivity]
  have hs1 : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using hn1)
  have hsN : n.sqrt ≤ n ^ 2 :=
    (Nat.sqrt_le_self n).trans (Nat.le_self_pow (by decide) n)
  have h := card_primes_Ioc_mul_squarefreeHarmonic_sq_le (H := 2 * n) hs1 hsN
  have heq : (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter Nat.Prime = primesBetweenSquares n := by
    ext m
    simp only [mem_primesBetweenSquares, mem_filter, mem_Ioc, Set.mem_Ioo]
    constructor <;> rintro ⟨⟨hl,hu⟩, hp⟩ <;> refine ⟨⟨hl, ?_⟩, hp⟩ <;> nlinarith
  rw [heq] at h
  change _ ≤ ((2 * n : ℕ) : ℝ) * G + (2 * (n.sqrt : ℝ)) ^ 2 at h
  push_cast at h
  have hs : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hbound : ((primesBetweenSquares n).card : ℝ) * G ^ 2 ≤ 2 * n * G + 4 * n := by
    linarith [show (2 * (n.sqrt : ℝ)) ^ 2 = 4 * (n.sqrt : ℝ) ^ 2 by ring]
  have hmargin : 16 ≤ (c - 8) * G := by
    have := (div_le_iff₀ hδ).mp hn
    nlinarith [mul_le_mul_of_nonneg_right hG hδ.le]
  have hmul := mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (α := ℝ) n)
  apply (mul_le_mul_iff_left₀ hpG).mp
  have htransfer := mul_le_mul_of_nonneg_left hG (show (0 : ℝ) ≤ (primesBetweenSquares n).card by
    positivity)
  nlinarith [mul_le_mul_of_nonneg_right htransfer hpG.le]


/-- A positive proportion of the roots in every sufficiently large dyadic block have
at least the specified number of primes in their square interval. -/
theorem eventually_many_prime_rich_square_intervals {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hbr : b + 16 * r < 3 / 2) :
    ∀ᶠ N : ℕ in Filter.atTop, r * N <
      (#{n ∈ Ico N (2 * N) | b * N < (primesBetweenSquares n).card * Real.log N} : ℝ) := by
  let c := 8 + (3 / 2 - b - 16 * r) / (4 * r)
  have hc : 8 < c := by
    apply lt_add_of_pos_right _ (div_pos (by linarith) (by positivity))
  have hmain : b + 2 * c * r < 3 / 2 := by dsimp [c]; field_simp; linarith
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (eventually_card_primesBetweenSquares_mul_log_le hc)
  have hP := tendsto_sum_card_primesBetweenSquares (a := 1) (b := 2) (by decide) (by decide)
  norm_num at hP
  filter_upwards [hP.eventually_const_lt hmain, Filter.eventually_ge_atTop N₀,
    Filter.eventually_gt_atTop 1] with N htotal hNN hN
  let I := Ico N (2 * N)
  let rich (n : ℕ) := b * N < (primesBetweenSquares n).card * Real.log N
  have hupper (n : ℕ) (hn : n ∈ I) : (primesBetweenSquares n).card * Real.log N ≤
      b * N + (if rich n then 2 * c * N else 0) := by
    by_cases hh : rich n
    · rw [ite_eq_left hh]
      have hlo := (mem_Ico.mp hn).1
      have hhi : (n : ℝ) ≤ 2 * N := by exact_mod_cast (mem_Ico.mp hn).2.le
      have hlog : Real.log N ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hlo)
      have hprime := hN₀ n (hNN.trans hlo)
      have hmul := mul_le_mul_of_nonneg_left hlog
        (Nat.cast_nonneg (α := ℝ) (primesBetweenSquares n).card)
      nlinarith [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) N),
        mul_le_mul_of_nonneg_left hhi (show 0 ≤ c by linarith)]
    · simpa only [ite_eq_right hh, add_zero] using le_of_not_gt hh
  have hsum := sum_le_sum hupper
  rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const,
    nsmul_eq_mul] at hsum
  have hcard : I.card = N := by simp only [I, Nat.card_Ico]; omega
  rw [hcard] at hsum
  change r * N < ((I.filter rich).card : ℝ)
  by_contra! hbad
  have hprod := mul_le_mul_of_nonneg_right hbad (show 0 ≤ 2 * c * N by
    have : 0 ≤ c := by linarith
    positivity)
  have hlt := (lt_div_iff₀ (show 0 < (N : ℝ)^2 by positivity)).mp htotal
  change (b + 2 * c * r) * (N : ℝ)^2 <
    (∑ n ∈ I, ((primesBetweenSquares n).card : ℝ)) * Real.log N at hlt
  linarith only [hsum, hprod, hlt]

end LegendreConjecture

/-- info: 'LegendreConjecture.eventually_many_prime_rich_square_intervals' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.eventually_many_prime_rich_square_intervals
