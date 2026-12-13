module

public import GRH
public import LegendreConjecture.ShrinkingMargin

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
