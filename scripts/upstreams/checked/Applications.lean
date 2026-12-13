module

public import MovingBound
public import LegendreConjecture.LongWindowCriterion

public section

namespace LegendreConjecture.Checked

open OneSidedZeros Filter

/-- The scale supplied by abc is existential. It gives no numerical starting index. -/
noncomputable def distanceConstant : ℕ :=
  Classical.choose (abc_nineEighths classicalAbc)

theorem legendre_of_windows {N : ℕ} (hprefix : LegendreThrough N)
    (htail : ∀ n, N < n → Nonempty (MovingWindowWitness distanceConstant n)) :
    LegendreConjecture :=
  legendre_of_movingWindow_witnesses (Classical.choose_spec (abc_nineEighths classicalAbc))
    hprefix htail

/-- Each summand is the normalized real part of the corresponding complex power. -/
theorem zeroSignalThrough_eq (n : ℕ) (right t : ℝ) :
    zeroSignalThrough n right t =
      ∑ z ∈ zerosThroughWindow n right, {r : ℝ | z.im ≤ r * height n}.indicator
        (fun _ ↦ (analyticOrderNatAt riemannZeta z : ℝ) *
          ((squareCenter n : ℂ) ^ (z - 1 / 2)).re / height n) t := by
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  unfold zerosThroughWindow at hz
  rw [Set.Finite.mem_toFinset] at hz
  obtain ⟨hzero, him, _⟩ := hz
  rw [normalized_zero_phase hzero him (show 0 < squareCenter n by unfold squareCenter; positivity)]

/-- Relative prime-side energy is uniformly small on all sufficiently long windows
at every sufficiently large prime-free anchor. -/
theorem prime_signal_energy {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ᶠ n : ℕ in atTop, emptyInterval n →
      ∀ η : ℝ → ℝ, BumpBounds η → ∀ a L : ℝ, L₀ ≤ L →
        (∫ t in a..a + L, primeSignal η n t ^ 2) ≤ δ * L :=
  eventually_prime_signal_energy (Classical.choose_spec (abc_nineEighths classicalAbc)) hδ

theorem deficit_le_residual {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ᶠ n : ℕ in atTop, emptyInterval n →
      ∀ η : ℝ → ℝ, BumpBounds η → ∀ a L : ℝ, L₀ ≤ L →
        deficitEnergy n a L ≤ 2 * residualEnergy η n a L + δ * L :=
  eventually_deficit_le_residual (Classical.choose_spec (abc_nineEighths classicalAbc)) hδ

theorem eventual_legendre_of_energy_gap {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ L₀ : ℝ, 1 ≤ L₀ → ∀ᶠ n : ℕ in atTop,
      ∃ η : ℝ → ℝ, BumpBounds η ∧ ∃ a L : ℝ, L₀ ≤ L ∧
        2 * residualEnergy η n a L + δ * L < deficitEnergy n a L) :
    EventuallyLegendre :=
  eventually_legendre_of_energy_gap (Classical.choose_spec (abc_nineEighths classicalAbc)) hδ hgap

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.legendre_of_windows' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.legendre_of_windows

/-- info: 'LegendreConjecture.Checked.zeroSignalThrough_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.zeroSignalThrough_eq

/-- info: 'LegendreConjecture.Checked.prime_signal_energy' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.prime_signal_energy

/-- info: 'LegendreConjecture.Checked.deficit_le_residual' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.deficit_le_residual

/-- info: 'LegendreConjecture.Checked.eventual_legendre_of_energy_gap' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.eventual_legendre_of_energy_gap
