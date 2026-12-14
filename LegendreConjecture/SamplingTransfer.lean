module

public import LegendreConjecture.SamplingLocalization

/-! Finite critical-line reconstruction and its prime threshold under RH. -/

public section

namespace LegendreConjecture.IntegerSampling

open ArithmeticFunction (vonMangoldt)
open Filter OneSidedZeros Real

/-- The finite zero sample approximates the von Mangoldt function with uniform error. -/
theorem reconstruction_error_of_rh (rh : RiemannHypothesis)
    {a : ℝ} (ha : 0 < a) (ha' : 4 * a < π) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 6 ≤ m →
      |reconstructedSample m a - vonMangoldt m| ≤ C * log m / m := by
  obtain ⟨η, hη⟩ := exists_smoothBump
  exact reconstruction_error_of_localization rh hη ha ha' (sampling_critical_localization hη ha)

/-- The finite zero sample eventually exceeds the threshold exactly at primes. -/
theorem eventually_reconstructedSample_prime_of_rh (rh : RiemannHypothesis)
    {a : ℝ} (ha : 0 < a) (ha' : 4 * a < π) :
    ∀ᶠ m : ℕ in atTop, 3 * log (m : ℝ) / 4 < reconstructedSample m a ↔ m.Prime := by
  obtain ⟨η, hη⟩ := exists_smoothBump
  exact eventually_reconstructedSample_prime_of_localization rh hη ha ha'
    (sampling_critical_localization hη ha)

/-- Filtering all interior integers by the threshold eventually recovers the prime set. -/
theorem eventually_reconstructedSamples_between_squares_of_rh (rh : RiemannHypothesis)
    {a : ℝ} (ha : 0 < a) (ha' : 4 * a < π) :
    ∀ᶠ n : ℕ in atTop,
      (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter
        (fun m : ℕ ↦ 3 * log (m : ℝ) / 4 < reconstructedSample m a) = primesBetweenSquares n := by
  obtain ⟨η, hη⟩ := exists_smoothBump
  exact eventually_reconstructedSamples_between_squares rh hη ha ha'
    (sampling_critical_localization hη ha)

end LegendreConjecture.IntegerSampling

/-- info: 'LegendreConjecture.IntegerSampling.reconstruction_error_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.reconstruction_error_of_rh

/-- info: 'LegendreConjecture.IntegerSampling.eventually_reconstructedSample_prime_of_rh'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.eventually_reconstructedSample_prime_of_rh

/-- info: 'LegendreConjecture.IntegerSampling.eventually_reconstructedSamples_between_squares_of_rh'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LegendreConjecture.IntegerSampling.eventually_reconstructedSamples_between_squares_of_rh
