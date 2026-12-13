module

public import LegendreConjecture.CosineSamples
public import LegendreConjecture.CosineMomentRank
import Mathlib.Tactic.Ring

/-! # Exact prime counts from finitely many integer samples -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

open PrimePowerFilter Real
open scoped ArithmeticFunction

def cosineSampleOffset (n : ℕ) (i : Fin (2 * n)) : ℝ :=
  logRatio n (cosineMomentIndex n i) / windowRadius n

/-- The coefficient of the sampled sinc function at an interior integer. -/
def cosineSampleWeight (n : ℕ) (i : Fin (2 * n)) : ℝ :=
  let m := cosineMomentIndex n i
  Q |cosineSampleOffset n i| / sqrt m * Λ m * notch n m

/-- The matrix of iterated sample averages at `1`, indexed by the sum of row and column. -/
def sampleMatrix (n : ℕ) (D : ℝ → ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦ (cosineSampleStep^[i.val + j.val] D) 1

/-- For an odd function, agreement with the sinc sum at `1, …, 4 * n - 1` suffices
to recover the exact prime count between consecutive squares. -/
theorem rank_sampleMatrix {n : ℕ} (hn : 2 ≤ n) {D : ℝ → ℝ} (hD : Function.Odd D)
    (hSamples : ∀ b : ℤ, 1 ≤ b → b ≤ 4 * (n : ℤ) - 1 →
      D (b : ℝ) = ∑ i, cosineSampleWeight n i *
        ((b : ℝ) * sinc ((b : ℝ) * cosineSampleOffset n i))) :
    (sampleMatrix n D).rank = (primesBetweenSquares n).card := by
  let E (b : ℝ) : ℝ := ∑ i, cosineSampleWeight n i * (b * sinc (b * cosineSampleOffset n i))
  have hE (b : ℝ) :
      E b = ∑ i, cosineSampleWeight n i * (b * sinc (b * cosineSampleOffset n i)) := rfl
  have hMatrix : sampleMatrix n D = cosineMomentMatrix n := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    have hIterate := iterate_cosineSampleStep_one_congr_of_odd hD (odd_of_sinc_sum hE)
      (i.val + j.val) fun b hlo hhi ↦ hSamples b hlo (by omega)
    simp only [sampleMatrix, cosineMomentMatrix, Matrix.of_apply, hIterate,
      iterate_cosineSampleStep_one hE, cosineMoment]
    apply Finset.sum_congr rfl
    intro k _
    unfold cosineSampleWeight cosineSampleOffset cosineMomentWeight cosineMomentNode
      arithmeticWeight
    ring
  rw [hMatrix, rank_cosineMomentMatrix hn]

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.rank_sampleMatrix' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.rank_sampleMatrix
