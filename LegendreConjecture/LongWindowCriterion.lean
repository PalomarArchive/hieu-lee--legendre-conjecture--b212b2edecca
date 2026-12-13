module

public import LegendreConjecture.DeficitTransfer
public import LegendreConjecture.PrimeSignalEnergy
import Mathlib.Tactic.Linarith

/-! A long-window criterion using integrated one-sided error instead of pointwise error. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter

/-- On a prime-free anchor, a positive deficit on long windows forces comparable
one-sided error in the explicit formula. Both energies use the actual zeta zeros. -/
theorem eventually_deficit_le_residual {K : ℕ} (habc : AbcNineEighths K) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ᶠ n : ℕ in atTop, emptyInterval n →
      ∀ η : ℝ → ℝ, BumpBounds η → ∀ a L : ℝ, L₀ ≤ L →
        deficitEnergy n a L ≤ 2 * residualEnergy η n a L + δ * L := by
  obtain ⟨L₀, hL₀, h⟩ := eventually_prime_signal_energy habc (half_pos hδ)
  refine ⟨L₀, hL₀, ?_⟩
  filter_upwards [h] with n hn
  intro he η hη a L hL
  exact (deficitEnergy_le η n a L (by linarith)).trans (add_le_add le_rfl
    (by linarith only [hn he η hη a L hL]))

/-- It suffices to separate the two measured energies on one sufficiently long
window per anchor. The length threshold is chosen before the anchor threshold. -/
theorem eventually_legendre_of_energy_gap {K : ℕ} (habc : AbcNineEighths K) {δ : ℝ}
    (hδ : 0 < δ)
    (hgap : ∀ L₀ : ℝ, 1 ≤ L₀ → ∀ᶠ n : ℕ in atTop,
      ∃ η : ℝ → ℝ, BumpBounds η ∧ ∃ a L : ℝ, L₀ ≤ L ∧
        2 * residualEnergy η n a L + δ * L < deficitEnergy n a L) :
    EventuallyLegendre := by
  obtain ⟨L₀, hL₀, he⟩ := eventually_deficit_le_residual habc hδ
  filter_upwards [he, hgap L₀ hL₀] with n hn hg
  obtain ⟨η, hη, a, L, hL, hlt⟩ := hg
  by_contra hempty
  exact hlt.not_ge (hn hempty η hη a L hL)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_deficit_le_residual' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_deficit_le_residual

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_energy_gap' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_energy_gap
