module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Linarith

/-! Consequences of RH or Dirichlet nonvanishing for the zeta half-plane. -/

@[expose] public section

namespace LegendreConjecture

/-- Nonvanishing of Mathlib's zeta function to the right of a fixed line. -/
def ZetaZeroFree (σ : ℝ) : Prop :=
  ∀ s : ℂ, σ < s.re → riemannZeta s ≠ 0

/-- The right-half-plane statement in the compact GRH proof by Sernau et al. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem dirichletLNonvanishingRightOfHalf_of_primitive
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ s : ℂ, 1 / 2 < s.re → χ.LFunction s ≠ 0) :
    DirichletLNonvanishingRightOfHalf := by
  intro q _ χ s hs hχs
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprimitive : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    refine hχs.imp_left fun hχ hψ ↦ hχ ?_
    rw [← χ.changeLevel_primitiveCharacter, DirichletCharacter.changeLevel_eq_one_iff]
    exact hψ
  rw [← χ.changeLevel_primitiveCharacter,
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hprimitive]
  refine mul_ne_zero (h χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs)
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hnorm : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc
      _ ≤ ‖(p : ℂ) ^ (-s)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one p)
      _ < 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hp'.pos, Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp'.one_lt) (by linarith)
  refine sub_ne_zero.mpr fun heq ↦ ?_
  rw [← heq, norm_one] at hnorm
  exact (lt_irrefl 1) hnorm

theorem zetaZeroFree_of_riemannHypothesis (h : RiemannHypothesis) :
    ZetaZeroFree (1 / 2) := by
  intro s hs
  by_cases hp : s = 1
  · exact hp ▸ riemannZeta_one_ne_zero
  · intro hz
    have hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      norm_num [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.natCast_re] at hs
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact hs.ne' (h s hz hnt hp)

theorem zetaZeroFree_of_dirichletLNonvanishingRightOfHalf
    (h : DirichletLNonvanishingRightOfHalf) : ZetaZeroFree (1 / 2) := by
  intro s hs
  by_cases hp : s = 1
  · exact hp ▸ riemannZeta_one_ne_zero
  · rw [← DirichletCharacter.LFunction_modOne_eq (χ := 1)]
    exact h 1 1 s hs (Or.inr hp)

/-- The zeta half-plane stated in OpenAI's Quasi-Riemann Hypothesis comparator challenge. -/
def OpenAIQuasiRiemann : Prop := ZetaZeroFree (7 / 8)

theorem openAIQuasiRiemann_of_riemannHypothesis (h : RiemannHypothesis) :
    OpenAIQuasiRiemann :=
  fun s hs ↦ zetaZeroFree_of_riemannHypothesis h s (by linarith)

end LegendreConjecture

/-- info: 'LegendreConjecture.dirichletLNonvanishingRightOfHalf_of_primitive' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.dirichletLNonvanishingRightOfHalf_of_primitive
