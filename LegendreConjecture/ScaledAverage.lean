module

public import LegendreConjecture.ExteriorMargin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scaled average on the full sequence and off a sparse exceptional set. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real Finset
open scoped Topology

@[expose] noncomputable def scaledAverage (n : ℕ) : ℝ :=
  (1 / 2 - cutoffAverage n) * n / log ((n : ℝ) + 1)

private theorem log_succ_bound {n : ℕ} (hn : 2 ≤ n) :
    0 < log ((n : ℝ) + 1) ∧ log ((n : ℝ) + 1) ≤ 2 * log n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨log_pos (by linarith), ?_⟩
  simpa only [log_pow, Nat.cast_ofNat] using
    log_le_log (by positivity : 0 < (n : ℝ) + 1) (by nlinarith : (n : ℝ) + 1 ≤ (n : ℝ)^2)

/-- A scaled average bounded below, even by a negative constant, forces
many primes at that anchor once the exterior contribution is retained. -/
theorem scaled_average_prime_count (rh : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      scaledAverage n + c * n / (log n)^4 ≤ (primesBetweenSquares n).card := by
  obtain ⟨c,hc,h⟩ := exterior_margin rh
  refine ⟨c/4, by positivity, ?_⟩
  filter_upwards [h,eventually_ge_atTop (2 : ℕ)] with n hn hn2
  obtain ⟨hl,hu⟩ := log_succ_bound hn2
  have hl' : 0 < log n := by linarith only [hl, hu]
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : (∑ p ∈ primesBetweenSquares n, log p) ≤
      (primesBetweenSquares n).card * (2 * log ((n : ℝ) + 1)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hmem,hp'⟩ := mem_primesBetweenSquares.mp hp
    have hu' : (p : ℝ) < ((n : ℝ) + 1)^2 := by exact_mod_cast hmem.2
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (Nat.cast_pos.mpr hp'.pos) hu'.le
  have h1 := hn.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hsum hn0.le))
  calc
    _ ≤ scaledAverage n + c * n / (2 * (log n)^3 * log ((n : ℝ) + 1)) := by
      apply add_le_add le_rfl
      rw [div_mul_eq_mul_div, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hl'.le 3)]
    _ ≤ _ := by
      unfold scaledAverage
      field_simp at h1 ⊢
      linarith only [h1]

/-- As the index tends to infinity through empty anchors, the scaled average
tends to minus infinity. This does not assert that infinitely many such anchors exist. -/
theorem empty_scaled_tendsto_atBot (rh : RiemannHypothesis) :
    Tendsto scaledAverage (atTop ⊓ 𝓟 {n | emptyInterval n}) atBot := by
  obtain ⟨c,hc,h⟩ := scaled_average_prime_count rh
  apply tendsto_atBot.2
  intro b
  have ha : 0 < (|b| + 1) / c := by positivity
  rw [eventually_inf_principal]
  filter_upwards [h, eventually_log_power_le 4 ha, eventually_ge_atTop (2 : ℕ)]
    with n hn hs hn2
  intro he
  have hl : 0 < log n := log_pos (by exact_mod_cast hn2 : (1 : ℝ) < n)
  rw [emptyInterval.primes_eq_empty he, card_empty, Nat.cast_zero] at hn
  have hlarge : |b| + 1 ≤ c * n / (log n)^4 := by
    field_simp at hs ⊢
    linarith only [hs]
  linarith only [hn,hlarge,neg_le_abs b]

/-- It now suffices to rule out positive overshoots on the inverse-cube
logarithmic scale. This allows the average to exceed one half. -/
theorem eventually_legendre_of_small_overshoot (rh : RiemannHypothesis)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      cutoffAverage n ≤ 1 / 2 + ε / (log n)^3) : EventuallyLegendre := by
  obtain ⟨c,hc,hb⟩ := exterior_margin rh
  filter_upwards [hb, h (c/4) (by positivity), eventually_ge_atTop (2 : ℕ)] with n hn hu hn2
  by_contra he
  have hempty : emptyInterval n := he
  rw [hempty.primes_eq_empty, sum_empty, zero_div, add_zero] at hn
  have hl : 0 < log n := log_pos (by exact_mod_cast hn2 : (1 : ℝ) < n)
  field_simp at hn hu
  linarith only [hn,hu,hc]

open scoped Classical in
/-- A single set of at most O(log² N) exceptions per dyadic block suffices
for the requested limit. This result uses only the energy of the ordinates. -/
theorem scaled_average_off_sparse_set :
    ∃ E : Set ℕ, Tendsto scaledAverage (atTop ⊓ 𝓟 Eᶜ) atTop ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
        (((Ico N (2 * N)).filter (· ∈ E)).card : ℝ) ≤ K * (log N)^2 := by
  let E := {n | 1/4 ≤ cutoffAverage n}
  refine ⟨E, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro b
    rw [eventually_inf_principal]
    filter_upwards [eventually_log_power_le 1 (show 0 < 8 * (|b|+1) by positivity),
      eventually_ge_atTop (2 : ℕ)] with n h hn
    intro hnot
    have hq : cutoffAverage n < 1/4 := lt_of_not_ge hnot
    obtain ⟨hl,hu⟩ := log_succ_bound hn
    rw [pow_one] at h
    unfold scaledAverage
    apply (le_div_iff₀ hl).mpr
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith only [h, mul_le_mul_of_nonneg_right hq.le hn0,
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ |b|+1),
      mul_le_mul_of_nonneg_right (le_abs_self b) hl.le, hl]
  · obtain ⟨K,hK,h⟩ := average_exception_count (show (0 : ℝ) < 1/4 by norm_num)
    refine ⟨K,hK,?_⟩
    filter_upwards [h] with N hn
    apply hn _ (filter_subset _ _)
    exact fun n hmem ↦ le_trans (show 1/4 ≤ cutoffAverage n from
      (mem_filter.mp hmem).2) (le_abs_self _)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.scaled_average_prime_count' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.scaled_average_prime_count

/-- info: 'LegendreConjecture.OneSidedZeros.empty_scaled_tendsto_atBot' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.empty_scaled_tendsto_atBot

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_small_overshoot' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_small_overshoot

/-- info: 'LegendreConjecture.OneSidedZeros.scaled_average_off_sparse_set' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.scaled_average_off_sparse_set
