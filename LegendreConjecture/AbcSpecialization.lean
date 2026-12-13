module

public import LegendreConjecture.PowerFilterCount
public import LegendreConjecture.PronicPowerDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Data.Set.Pairwise.Basic

public section

namespace LegendreConjecture

/-- The constant-multiple form of classical ABC, with the radical written as a prime product. -/
@[expose] def ClassicalAbc : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

theorem abc_integer_bound (h : ClassicalAbc) (d : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
      c ^ d ≤ K * ((a * b * c).primeFactors.prod id) ^ (d + 1) := by
  have hdReal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨K, hK⟩ := h (1 / (d : ℝ)) (div_pos zero_lt_one hdReal)
  refine ⟨Nat.ceil K ^ d, ?_⟩
  have hExponent : (1 + 1 / (d : ℝ)) * (d : ℝ) = ((d + 1 : ℕ) : ℝ) := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hdReal.ne', Nat.cast_add, Nat.cast_one]
  intro a b c ha hb hab hcop
  have hc : 0 < c := hab ▸ Nat.add_pos_left ha b
  have hac : a.Coprime c := hab ▸ Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := hab ▸ Nat.coprime_add_self_right.mpr hcop.symm
  have hPairwise : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    refine Set.pairwise_insert_of_symm.mpr ⟨Set.pairwise_pair_of_symm.mpr fun _ ↦ hbc, ?_⟩
    intro x hx _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hcop
    · exact hac
  let r := (a * b * c).primeFactors.prod id
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hBound : (c : ℝ) ≤ (Nat.ceil K : ℝ) * (r : ℝ) ^ (1 + 1 / (d : ℝ)) :=
    (hK a b c ha hb hc hPairwise hab).le.trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Real.rpow_nonneg hr _))
  have hPower := pow_le_pow_left₀ (Nat.cast_nonneg c : 0 ≤ (c : ℝ)) hBound d
  rw [mul_pow, ← Real.rpow_mul_natCast hr, hExponent, Real.rpow_natCast] at hPower
  exact_mod_cast hPower

theorem primeFactors_prod_eq_radical (m : ℕ) :
    m.primeFactors.prod id = UniqueFactorizationMonoid.radical m :=
  Nat.radical_eq_prod_primeFactors.symm

namespace PrimePowerFilter

theorem abc_eightyFourOverEightyThree (h : ClassicalAbc) :
    ∃ K, AbcEightyFourOverEightyThree K := by
  obtain ⟨K, hK⟩ := abc_integer_bound h 83 (by decide)
  exact ⟨K, fun a b c ha hb hc hp ↦ by
    rw [← primeFactors_prod_eq_radical]
    exact hK a b c ha hb hc hp⟩

end PrimePowerFilter

theorem abc_nineEighths (h : ClassicalAbc) : ∃ K, AbcNineEighths K := by
  obtain ⟨K, hK⟩ := abc_integer_bound h 8 (by decide)
  exact ⟨K, fun a b c ha hb _ hp _ _ hc ↦ hK a b c ha hb hc hp⟩

end LegendreConjecture

/-- info: 'LegendreConjecture.abc_integer_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.abc_integer_bound

/-- info: 'LegendreConjecture.primeFactors_prod_eq_radical' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.primeFactors_prod_eq_radical
