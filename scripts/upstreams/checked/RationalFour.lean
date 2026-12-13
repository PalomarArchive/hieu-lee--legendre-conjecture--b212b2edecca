module

public import Higher
import RationalHeight
import RationalSupport

public section

namespace LegendreConjecture.Checked

/-- The rational four-term inequality. A small last coordinate suffices for
the height estimate, and the support can be any common multiple. -/
theorem integer_four_term :
    ∃ (P : MvPolynomial (Fin 3) ℚ) (C : ℝ), P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
      ∀ (a : Fin 4 → ℚ) (b c m : ℕ), 0 < b → 0 < c → 0 < m →
        a 0 = b → a 3 = -(c : ℚ) → (∑ i, a i) = 0 → (∀ i, a i ≠ 0) →
        (∀ i, ∃ z : ℤ, a i = (z : ℚ) ∧ z.natAbs ∣ m) →
        MvPolynomial.eval (a ∘ Fin.castSucc) P ≠ 0 →
        8 * Real.log b ≤ 9 * Real.log (m.primeFactors.prod id : ℕ) + 8 * Real.log c + C := by
  obtain ⟨P, hP, hh, _, h⟩ := OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc 3 (by decide) (1 / 8) (by norm_num) 1 le_rfl
  obtain ⟨C, hC⟩ := h 1 zero_lt_one
  refine ⟨P,
    9 * OAI.NumberTheory.Vojta.Unbounded.charge ℚ ℚ +
      8 * C * OAI.NumberTheory.Vojta.Unbounded.cost 1 ℚ, hP, hh, ?_⟩
  intro a b c m hb hc hm h0 h3 hsum hne hdiv heval
  have hdim : Module.finrank ℚ (OAI.NumberTheory.Vojta.Unbounded.ratioField ℚ a) ≤ 1 := by
    let K := OAI.NumberTheory.Vojta.Unbounded.ratioField ℚ a
    have hle := LinearMap.finrank_le_finrank_of_injective
      (show Function.Injective K.val.toLinearMap from K.val.injective)
    simpa only [Module.finrank_self] using hle
  have habc := hC ℚ ℚ a hsum hne heval hdim
  have hr : OAI.NumberTheory.Vojta.Unbounded.radical a ≤ Real.log (m.primeFactors.prod id : ℕ) := by
    refine le_trans ?_ (rational_radical_le a m hm hdiv)
    apply le_of_eq
    unfold OAI.NumberTheory.Vojta.Unbounded.radical
    apply finsum_congr
    intro v
    split_ifs <;> rfl
  have ht : Real.log (b : ℝ) ≤ OAI.NumberTheory.Vojta.Unbounded.tupleHeight a + Real.log (c : ℝ) :=
    rational_height_le a b c hb hc h0 h3
  linarith only [habc, hr, ht]

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.integer_four_term' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.integer_four_term
