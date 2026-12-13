module

public import GRH
public import LegendreConjecture.MovingWindowCriterion

public section

namespace LegendreConjecture.Checked

open OneSidedZeros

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

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.legendre_of_windows' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.legendre_of_windows

/-- info: 'LegendreConjecture.Checked.zeroSignalThrough_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.zeroSignalThrough_eq
