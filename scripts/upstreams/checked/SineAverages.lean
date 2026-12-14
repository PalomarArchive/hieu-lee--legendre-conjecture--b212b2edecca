module

public import GRH
public import LegendreConjecture.SineTransfer

/-! Sine-probe estimates using the kernel-checked Riemann hypothesis. -/

public section

namespace LegendreConjecture.Checked

open OneSidedZeros Filter Real

theorem sineProbe_prime_mass {β ε : ℝ} (hβ : 0 < β) (hu : β < π) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      sin β * (4 * β / π - 3) ≤ 2 * sineProbe β n +
        (∑ p ∈ primesBetweenSquares n, log p) / n + ε :=
  OneSidedZeros.sineProbe_prime_mass rh hβ hu he

theorem sineProbe_prime_count_of_upper {β δ : ℝ} (hβ : 0 < β) (hu : β < π) (hδ : 0 < δ)
    (hz : ∀ᶠ n : ℕ in atTop, sineProbe β n ≤ sineProbeThreshold β - δ) :
    ∀ᶠ n : ℕ in atTop,
      δ * n / (2 * log ((n : ℝ) + 1)) ≤ (primesBetweenSquares n).card :=
  OneSidedZeros.sineProbe_prime_count_of_upper rh hβ hu hδ hz

theorem sineProbe_five_pi_div_six_lower_of_empty {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, emptyInterval n → 1 / 12 - ε ≤ sineProbe (5 * π / 6) n :=
  OneSidedZeros.sineProbe_five_pi_div_six_lower_of_empty rh he

theorem eventually_legendre_of_sineProbe {β δ : ℝ} (hβ : 0 < β) (hu : β < π) (hδ : 0 < δ)
    (hz : ∀ᶠ n : ℕ in atTop, sineProbe β n ≤ sineProbeThreshold β - δ) :
    EventuallyLegendre :=
  OneSidedZeros.eventually_legendre_of_sineProbe rh hβ hu hδ hz

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.sineProbe_prime_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.sineProbe_prime_mass

/-- info: 'LegendreConjecture.Checked.sineProbe_prime_count_of_upper' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.sineProbe_prime_count_of_upper

/-- info: 'LegendreConjecture.Checked.sineProbe_five_pi_div_six_lower_of_empty' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.sineProbe_five_pi_div_six_lower_of_empty

/-- info: 'LegendreConjecture.Checked.eventually_legendre_of_sineProbe' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.eventually_legendre_of_sineProbe
