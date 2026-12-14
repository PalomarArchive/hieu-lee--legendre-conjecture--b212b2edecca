module

public import GRH
public import LegendreConjecture.ShrinkingMargin
public import LegendreConjecture.PrimeBalance
public import LegendreConjecture.PointwiseAverage
public import LegendreConjecture.LogSlack
public import LegendreConjecture.PairTransfer

/-! Specializations that use the kernel-checked critical-line theorem. -/

public section

namespace LegendreConjecture.Checked

open OneSidedZeros Filter Real Finset

theorem square_explicit_formula {η : ℝ → ℝ} (hη : SmoothBump η) {n : ℕ}
    (hn : 4 ≤ n) : LocalExplicitFormula η n :=
  localExplicitFormula_of_rh rh hη hn

open scoped Classical in
theorem empty_count :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (((Ico N (2 * N)).filter emptyInterval).card : ℝ) ≤ K * (log N)^2 :=
  empty_count_of_rh rh

open scoped Classical in
theorem sparse_low_count {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (((Ico N (2 * N)).filter fun n ↦
        (primesBetweenSquares n).card * log ((n : ℝ) + 1) * 2 ≤ (1 - δ) * n).card : ℝ) ≤
          K * (log N)^2 :=
  sparse_low_count_of_rh rh hd

theorem eventually_legendre_of_average {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ᶠ n : ℕ in atTop, cutoffAverage n ≤ 1 / 2 - ε) :
    EventuallyLegendre :=
  eventually_legendre_of_rh_average rh hε hz

theorem empty_average_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, emptyInterval n →
      (1 / 2 - cutoffAverage n) * n ≤ K * log ((n : ℝ) + 1) := by
  obtain ⟨K,hK,h⟩ := empty_average_margin rh
  obtain ⟨N,hN⟩ := eventually_at_most_two_proper_powers
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (4 : ℕ)] with n hn hn'
  exact h n hn' (hN n hn)

theorem eventually_legendre_of_scaled_average
    (hz : Tendsto (fun n : ℕ ↦ (1 / 2 - cutoffAverage n) * n / log ((n : ℝ) + 1))
      atTop atTop) : EventuallyLegendre :=
  eventually_legendre_of_growing_margin rh (eventually_atTop.mpr
    eventually_at_most_two_proper_powers) hz

theorem scaled_margin_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      scaledAverage n + c * n / (log n)^4 ≤ (primesBetweenSquares n).card :=
  scaled_average_prime_count rh

theorem scaled_margin_on_empty :
    Tendsto scaledAverage (atTop ⊓ 𝓟 {n | emptyInterval n}) atBot :=
  empty_scaled_tendsto_atBot rh

theorem legendre_of_small_overshoot
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      cutoffAverage n ≤ 1 / 2 + ε / (log n)^3) : EventuallyLegendre :=
  eventually_legendre_of_small_overshoot rh h

theorem legendre_of_pair_estimate
    (h : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n → pairEstimate n) : EventuallyLegendre :=
  eventually_legendre_of_pair_estimate rh h

theorem scaled_margin_iff_prime_balance {η : ℝ → ℝ} (hη : SmoothBump η) :
    Tendsto scaledAverage atTop atTop ↔ Tendsto (primeBalance η) atTop atTop :=
  scaled_average_iff_balance rh (eventually_atTop.mpr
    eventually_at_most_two_proper_powers) hη

theorem overshoot_iff_local_prime_score :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, cutoffAverage n ≤ 1 / 2 + ε / (log n)^3) ↔
    ∀ D : ℝ, 1 ≤ D → ∀ᶠ n : ℕ in atTop, 0 < localPrimeScore n (D * log n) :=
  overshoot_iff_local_score rh

theorem pointwise_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      1/2 + c / (log n)^3 ≤ cutoffAverage n + centralPrimeMass n ∧
      cutoffAverage n + centralPrimeMass n ≤ 622225/1000000 + ε / (log n)^3 := by
  obtain ⟨c,hc,h⟩ := pointwise_margin_with_mass rh
  exact ⟨c,hc,fun _ he ↦ h.and (pointwise_average_with_mass rh he)⟩

theorem cutoff_average_upper_bound :
    ∀ᶠ n : ℕ in atTop, cutoffAverage n < 6223 / 10000 :=
  pointwise_average_lt rh

/-- Every sufficiently large square center has a prime within a constant times its base
times the logarithm of the base. -/
theorem prime_near_square :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      p.Prime ∧ |(p : ℝ) - squareCenter n| ≤ K * n * log n :=
  eventually_prime_near_square_of_rh rh

/-- Every sufficiently large square is followed by a prime before the square whose base
is larger by the ceiling of a constant times its logarithm. -/
theorem prime_in_square_run :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      p.Prime ∧ n ^ 2 < p ∧ p < (n + ⌈K * log n⌉₊) ^ 2 :=
  eventually_prime_in_square_run_of_rh rh

/-- Every sufficiently large real base has a prime strictly between its power of fixed
exponent greater than two and the same power of the next base. -/
theorem prime_between_real_powers {α : ℝ} (hα : 2 < α) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x ^ α < p ∧ (p : ℝ) < (x + 1) ^ α :=
  eventually_prime_between_real_powers_of_rh rh hα

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.square_explicit_formula' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.square_explicit_formula

/-- info: 'LegendreConjecture.Checked.empty_count' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.empty_count

/-- info: 'LegendreConjecture.Checked.sparse_low_count' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.sparse_low_count

/-- info: 'LegendreConjecture.Checked.eventually_legendre_of_average' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.eventually_legendre_of_average

/-- info: 'LegendreConjecture.Checked.empty_average_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.empty_average_bound

/-- info: 'LegendreConjecture.Checked.eventually_legendre_of_scaled_average' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.eventually_legendre_of_scaled_average

/-- info: 'LegendreConjecture.Checked.scaled_margin_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.scaled_margin_bound

/-- info: 'LegendreConjecture.Checked.scaled_margin_on_empty' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.scaled_margin_on_empty

/-- info: 'LegendreConjecture.Checked.legendre_of_small_overshoot' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.legendre_of_small_overshoot

/-- info: 'LegendreConjecture.Checked.legendre_of_pair_estimate' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.legendre_of_pair_estimate

/-- info: 'LegendreConjecture.Checked.scaled_margin_iff_prime_balance' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.scaled_margin_iff_prime_balance

/-- info: 'LegendreConjecture.Checked.overshoot_iff_local_prime_score' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.overshoot_iff_local_prime_score

/-- info: 'LegendreConjecture.Checked.pointwise_bounds' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.pointwise_bounds

/-- info: 'LegendreConjecture.Checked.cutoff_average_upper_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.cutoff_average_upper_bound

/-- info: 'LegendreConjecture.Checked.prime_near_square' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.prime_near_square

/-- info: 'LegendreConjecture.Checked.prime_in_square_run' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.prime_in_square_run

/-- info: 'LegendreConjecture.Checked.prime_between_real_powers' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.prime_between_real_powers
