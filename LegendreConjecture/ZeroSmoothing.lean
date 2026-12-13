module

public import LegendreConjecture.ZeroTail
public import LegendreConjecture.SmoothedIndicator
public import LegendreConjecture.ZeroBands

/-! Comparison of the smoothed cosine sum with the hard cutoff. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset MeasureTheory

/-- The cosine contribution of a positive zeta zero with a smoothed cutoff. -/
@[expose] noncomputable def softTerm (φ : ℝ → ℝ) (n : ℕ) (V : ℝ) (z : ℂ) : ℝ := by
  classical
  exact if riemannZeta z = 0 ∧ 0 < z.im then
    zeroMass z * Real.cos (z.im * Real.log (squareCenter n)) * softIndicator φ V z.im
  else 0

/-- The smoothed cosine sum over positive zeta zeros. -/
@[expose] noncomputable def softC (φ : ℝ → ℝ) (n : ℕ) (V : ℝ) : ℝ :=
  ∑' z : ℂ, softTerm φ n V z

/-- The cubic moment gives a logarithmic bound on the cutoff error, uniformly in the anchor. -/
theorem softC_error {φ : ℝ → ℝ} (hφ : Integrable φ) (hone : (∫ v, φ v) = 1)
    (hm : Integrable (fun v ↦ (1 + |v|) ^ 3 * |φ v|)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (V : ℝ), 0 ≤ V →
      Summable (softTerm φ n V) ∧ |softC φ n V - ExactCosineCriterion.C n V| ≤
        K * Real.log (V + 10) := by
  classical
  obtain ⟨A, hA, htail⟩ := zeta_tail_bound
  let moment : ℝ := ∫ v, (1 + |v|) ^ 3 * |φ v|
  have hmoment : 0 ≤ moment := integral_nonneg fun v ↦
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (abs_nonneg v)) _) (abs_nonneg _)
  refine ⟨(1 + moment) * A, mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hmoment) hA, ?_⟩
  intro n V hV
  let amplitude (z : ℂ) := zeroMass z * Real.cos (z.im * Real.log (squareCenter n))
  let hard (z : ℂ) := if z ∈ positiveZeros V then amplitude z else 0
  let error (z : ℂ) := softTerm φ n V z - hard z
  have hhard_zero (z : ℂ) (hz : z ∉ positiveZeros V) : hard z = 0 := ite_eq_right hz
  have hpoint (z : ℂ) (hz : riemannZeta z = 0 ∧ 0 < z.im) :
      |error z| ≤ moment * (zeroMass z / (1 + |z.im - V|) ^ 3) := by
    have hhard : hard z = amplitude z * (if z.im ≤ V then 1 else 0) := by
      by_cases hle : z.im ≤ V <;> simp [hard, hz.1, hz.2, hle]
    have hamp : |amplitude z| ≤ zeroMass z := by
      dsimp only [amplitude]
      rw [abs_mul, abs_of_nonneg (zeroMass_nonneg z)]
      exact mul_le_of_le_one_right (zeroMass_nonneg z) (Real.abs_cos_le_one _)
    calc
      |error z| = |amplitude z| * |softIndicator φ V z.im - (if z.im ≤ V then 1 else 0)| := by
        dsimp only [error]
        rw [hhard, softTerm, ite_eq_left hz, ← mul_sub, abs_mul]
      _ ≤ zeroMass z * (moment / (1 + |z.im - V|) ^ 3) :=
        mul_le_mul hamp (abs_softIndicator_sub_le hφ hone hm hV hz.2.le)
          (abs_nonneg _) (zeroMass_nonneg z)
      _ = _ := by rw [← mul_div_assoc, mul_comm (zeroMass z), mul_div_assoc]
  have hfinite (S : Finset ℂ) : (∑ z ∈ S, |error z|) ≤ (1 + moment) * A * Real.log (V + 10) := by
    let T := S.filter fun z ↦ riemannZeta z = 0 ∧ 0 < z.im
    have hT (z : ℂ) (hz : z ∈ T) : riemannZeta z = 0 ∧ 0 < z.im := (mem_filter.mp hz).2
    calc
      _ = ∑ z ∈ T, |error z| := by
        symm
        apply sum_filter_of_ne
        intro z _ herr
        by_contra hz
        have hmem : z ∉ positiveZeros V := by
          intro hm'
          obtain ⟨hzero, him, _⟩ := mem_positiveZeros.mp hm'
          exact hz ⟨hzero, him⟩
        exact herr (by
          simp only [error, hhard_zero z hmem, softTerm, ite_eq_right hz, sub_zero, abs_zero])
      _ ≤ ∑ z ∈ T, moment * (zeroMass z / (1 + |z.im - V|) ^ 3) :=
        sum_le_sum fun z hz ↦ hpoint z (hT z hz)
      _ ≤ moment * (A * Real.log (V + 10)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (htail V hV T hT) hmoment
      _ ≤ (1 + moment) * A * Real.log (V + 10) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (mul_nonneg hA.le (Real.log_nonneg (by linarith)))
  have habs : Summable (fun z ↦ |error z|) := summable_of_sum_le (fun z ↦ abs_nonneg _) hfinite
  have hhard : Summable hard := summable_of_ne_finset_zero hhard_zero
  have hsoft : Summable (softTerm φ n V) := by
    simpa only [error, sub_add_cancel] using habs.of_abs.add hhard
  have hhard_sum : (∑' z, hard z) = ExactCosineCriterion.C n V := by
    rw [tsum_eq_sum hhard_zero]
    apply sum_congr rfl
    intro z hz
    exact ite_eq_left hz
  refine ⟨hsoft, ?_⟩
  calc
    |softC φ n V - ExactCosineCriterion.C n V| = |∑' z, error z| := by
      rw [softC, ← hhard_sum, ← hsoft.tsum_sub hhard]
    _ ≤ ∑' z, |error z| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := error) (by simpa only [Real.norm_eq_abs] using habs)
    _ ≤ _ := Real.tsum_le_of_sum_le (fun z ↦ abs_nonneg _) hfinite

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.softC_error' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.softC_error
