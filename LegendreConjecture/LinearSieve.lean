module

public import LegendreConjecture.LinearOffset
public import LegendreConjecture.HarmonicSieve
import Mathlib.Tactic.Linarith

/-! A uniform prime mass bound for short windows in the linear offset. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real Finset

theorem linear_sieve : ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ n ≤ p) → ∀ x : ℝ,
    (∑ p ∈ S with x ≤ linearOffset n p ∧ linearOffset n p ≤ x + 1 / 2048, 2 * log n / n) ≤
      1001 / 512000 := by
  have hlog := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 40000000
  filter_upwards [hlog, eventually_ge_atTop (8000000 : ℕ)] with n hnlog hn
  intro S hS x
  change (40000000 : ℝ) ≤ log n at hnlog
  have hn' : (8000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith only [hn']
  let T := S.filter (fun p ↦ x ≤ linearOffset n p ∧ linearOffset n p ≤ x + 1 / 2048)
  change (∑ _p ∈ T, 2 * log n / n) ≤ 1001 / 512000
  by_cases hT : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hT, sum_empty]
    norm_num
  let a := T.min' hT
  let H := n / 2048 + 1
  have ha : a ∈ T := min'_mem T hT
  have han : n ≤ a := (hS a (mem_filter.mp ha).1).2
  have hax := (mem_filter.mp ha).2.1
  change x ≤ ((a : ℝ) - squareCenter n) / n at hax
  have hsub : T ⊆ (Ioc (a - 1) (a - 1 + H)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpS, _, hpx⟩ := mem_filter.mp hp
    have hap := min'_le T p hp
    change ((p : ℝ) - squareCenter n) / n ≤ x + 1 / 2048 at hpx
    have hspan : 2048 * p ≤ 2048 * a + n := by
      exact_mod_cast (show 2048 * (p : ℝ) ≤ 2048 * (a : ℝ) + n by
        nlinarith only [(le_div_iff₀ hn0).mp hax, (div_le_iff₀ hn0).mp hpx])
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, ?_⟩, (hS p hpS).1⟩
    dsimp [H]
    omega
  have hsqrt : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ n by omega))
  have hsqrt_a : n.sqrt ≤ a - 1 := by
    have := Nat.sqrt_lt_self (show 1 < n by omega)
    omega
  let G := sieveHarmonic n.sqrt
  have hG : log n ≤ 2 * G := log_le_twice_sieveHarmonic n
  have hG0 : 0 < G := by linarith only [hG, hnlog]
  have hcard : (T.card : ℝ) ≤ ((Ioc (a - 1) (a - 1 + H)).filter Nat.Prime).card := by
    exact_mod_cast card_le_card hsub
  have hsieve := card_primes_Ioc_mul_harmonic_sq_le (H := H) hsqrt hsqrt_a
  change _ ≤ (H : ℝ) * G + (2 * (n.sqrt : ℝ)) ^ 2 at hsieve
  have hsquare : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hH : (H : ℝ) ≤ (1 / 2048 + 1 / 4096000) * (n : ℝ) := by
    have hdiv : 2048 * (n / 2048) ≤ n := by omega
    have hdiv' : 2048 * ((n / 2048 : ℕ) : ℝ) ≤ n := by exact_mod_cast hdiv
    simp only [H, Nat.cast_add, Nat.cast_one]
    linarith only [hdiv', hn']
  have hcount : (T.card : ℝ) * G ≤ (1001 / 2048000) * (n : ℝ) := by
    apply (mul_le_mul_iff_right₀ hG0).mp
    have hleft := (mul_le_mul_of_nonneg_right hcard (sq_nonneg G)).trans hsieve
    have hlength := mul_le_mul_of_nonneg_right hH hG0.le
    have herror := mul_le_mul_of_nonneg_right
      (show (4 : ℝ) ≤ G / 4096000 by linarith only [hG, hnlog]) hn0.le
    nlinarith only [hleft, hsquare, hlength, herror]
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
  apply (div_le_iff₀ hn0).2
  have htransfer := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α := ℝ) T.card)
  linarith only [hcount, htransfer]

/-- An upper density bound on intervals of length n/2048 near the square.
The convention uses log(n²), hence the factor two. -/
@[expose] def LinearDensityBound (B : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ n^2 ≤ 2 * p ∧ p ≤ 2 * n^2) → ∀ x : ℝ,
    (∑ p ∈ S with x ≤ linearOffset n p ∧ linearOffset n p ≤ x + 1 / 2048, 2 * log n / n) ≤
      B / 2048

theorem linear_density_bound : LinearDensityBound (1001 / 250) := by
  filter_upwards [linear_sieve,eventually_ge_atTop (2 : ℕ)] with n h hn
  intro S hs x
  refine (h S (fun p hp ↦ ⟨(hs p hp).1, ?_⟩) x).trans (by norm_num)
  nlinarith [(hs p hp).2.1]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.linear_sieve' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.linear_sieve
