module

public import LegendreConjecture.CosineCumulative
public import LegendreConjecture.CosineSummability

/-! The exact cumulative cosine criterion and spectral sample rank. -/

public section

namespace LegendreConjecture.ExactCosineCriterion

/-- The compact sinc-notch test gives the explicit formula under RH. -/
theorem explicitFormula_of_rh (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) :
    ExplicitFormula n := by
  have hs := cosineAxisTest_summable_logResidueNorm hn 1
  exact explicitFormula_of_paired_cosine_sum rh hn hs (hasSum_pairedCosineResidue rh hn hs)

/-- Under RH, Legendre is equivalent to strictness of the cumulative cosine inequality. -/
theorem legendre_iff_forall_zero_lt_main_of_rh (rh : RiemannHypothesis) :
    LegendreConjecture ↔ ∀ n, 2 ≤ n → Z n < M n :=
  legendre_iff_forall_zero_lt_main (fun _ hn ↦ explicitFormula_of_rh rh hn)

/-- The rank of the signed spectral sample matrix counts the interior primes. -/
theorem rank_cosineResidueSample_eq {n : ℕ} (hn : 2 ≤ n) :
    (sampleMatrix n (cosineResidueSample n)).rank = (primesBetweenSquares n).card :=
  rank_cosineResidueSample hn (fun b _ _ ↦ cosineAxisTest_summable_logResidueNorm hn (b : ℝ))

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.explicitFormula_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.explicitFormula_of_rh

/-- info: 'LegendreConjecture.ExactCosineCriterion.legendre_iff_forall_zero_lt_main_of_rh'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.legendre_iff_forall_zero_lt_main_of_rh

/-- info: 'LegendreConjecture.ExactCosineCriterion.rank_cosineResidueSample_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.rank_cosineResidueSample_eq
