module

public import Mathlib
public import LegendreConjecture.AbcSpecialization
meta import Replay

set_option maxHeartbeats 0 in
-- Every declaration in the selected proof is checked by Lean's kernel.
run_cmd CheckedInputs.replay "ClassicalABC.ndjson" `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul

public section

namespace LegendreConjecture.Checked

theorem classicalAbc : ClassicalAbc :=
  OAI.NumberTheory.ABC.abc.variants.lt_constant_mul

theorem pronic_separation :
    ∃ K : ℕ, ∀ n m : ℕ, 1 ≤ n → IsPrimePow m → ¬ m.Prime →
      n ^ 2 < m → m < (n + 1) ^ 2 →
      2 * n + 1 ≤ K * 2 ^ 9 * 3 ^ 9 * Nat.dist (2 * m) (2 * n * (n + 1) + 1) ^ 9 := by
  obtain ⟨K, hK⟩ := abc_nineEighths classicalAbc
  exact ⟨K, fun _ _ ↦ pronic_le_abc_nonprime_prime_power_distance hK⟩

open PrimePowerFilter in
theorem eventually_at_most_two_proper_powers :
    ∃ N : ℕ, ∀ n ≥ N, (properPrimePowers n).card ≤ 2 :=
  eventually_card_properPrimePowers_le_two (abc_eightyFourOverEightyThree classicalAbc)

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.pronic_separation' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.pronic_separation

/-- info: 'LegendreConjecture.Checked.eventually_at_most_two_proper_powers' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.eventually_at_most_two_proper_powers
