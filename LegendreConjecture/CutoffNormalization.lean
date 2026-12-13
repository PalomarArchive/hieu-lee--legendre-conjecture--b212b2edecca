module

public import LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The normalized cutoff signal and its raw cosine sum. -/

public section

namespace LegendreConjecture.ExactCosineCriterion

open OneSidedZeros Real

/-- The raw cosine sum of positive-imaginary zeta zeros through cutoff `V`. -/
@[expose] noncomputable def C (n : ℕ) (V : ℝ) : ℝ :=
  ∑ z ∈ (finite_positive_zeta_zeros V).toFinset,
    (analyticOrderNatAt riemannZeta z : ℝ) * cos (z.im * log (squareCenter n))

end LegendreConjecture.ExactCosineCriterion

namespace LegendreConjecture.OneSidedZeros

open Real

/-- At or below the outer cutoff, the indicator selects exactly the raw sum's zeros. -/
theorem zeroSignalThrough_eq_raw (n : ℕ) {right t : ℝ} (ht : t ≤ right) :
    zeroSignalThrough n right t = ExactCosineCriterion.C n (t * height n) / height n := by
  classical
  have hcutoff : t * height n ≤ right * height n :=
    mul_le_mul_of_nonneg_right ht (by unfold height; positivity)
  have hfilter :
      (zerosThroughWindow n right).filter (fun z ↦ z.im ≤ t * height n) =
        (finite_positive_zeta_zeros (t * height n)).toFinset := by
    ext z
    simp only [zerosThroughWindow, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hz, him, _⟩, hzt⟩ ↦ ⟨hz, him, hzt⟩,
      fun ⟨hz, him, hzt⟩ ↦ ⟨⟨hz, him, hzt.trans hcutoff⟩, hzt⟩⟩
  rw [zeroSignalThrough, ExactCosineCriterion.C, Finset.sum_div, ← hfilter, Finset.sum_filter]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

theorem raw_large_of_cutoff {N n : ℕ} (hN : 1 ≤ N) (hn : n ∈ Finset.Ico N (2 * N))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (2 * π)) {δ : ℝ} (hd : 0 ≤ δ)
    (hlarge : δ < |zeroSignal n t|) :
    0 ≤ t * height n ∧ t * height n ≤ 32 * N ∧
      δ * N ≤ |ExactCosineCriterion.C n (t * height n)| := by
  obtain ⟨hnLower, hnUpper⟩ := Finset.mem_Ico.mp hn
  obtain ⟨htNonneg,htUpper⟩ := ht
  have hheightPos : 0 < height n := by unfold height; positivity
  have hNReal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnLowerReal : (N : ℝ) ≤ n := by exact_mod_cast hnLower
  have hnUpperReal : (n : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hnUpper
  have hheightLower : (N : ℝ) ≤ height n := by unfold height; linarith only [hnLowerReal]
  have hheightUpper : height n ≤ 4 * (N : ℝ) := by
    unfold height
    linarith only [hnUpperReal, hNReal]
  have htEight : t ≤ 8 := by linarith only [htUpper, pi_lt_four]
  change δ < |zeroSignalThrough n (2 * π) t| at hlarge
  rw [zeroSignalThrough_eq_raw n htUpper, abs_div, abs_of_pos hheightPos] at hlarge
  refine ⟨mul_nonneg htNonneg hheightPos.le, ?_, ?_⟩
  · calc
      t * height n ≤ 8 * height n := mul_le_mul_of_nonneg_right htEight hheightPos.le
      _ ≤ 32 * N := by linarith only [hheightUpper]
  · calc
      δ * N ≤ δ * height n :=
        mul_le_mul_of_nonneg_left hheightLower hd
      _ ≤ _ := ((lt_div_iff₀ hheightPos).mp hlarge).le

/-- An exceptional cutoff gives a large raw sum at a height in the dyadic range. -/
theorem raw_large_of_exceptional {N n : ℕ} (hN : 1 ≤ N) (hn : n ∈ Finset.Ico N (2 * N))
    {t : ℝ} (ht : t ∈ exceptional (zeroSignal n)) :
    0 ≤ t * height n ∧ t * height n ≤ 32 * N ∧
      (1 / 16 : ℝ) * N ≤ |ExactCosineCriterion.C n (t * height n)| := by
  obtain ⟨⟨htLower, htUpper⟩, hlarge⟩ := ht
  have ht0 : 0 ≤ t := by linarith
  refine raw_large_of_cutoff hN hn ⟨ht0, htUpper⟩ (by norm_num) ?_
  exact lt_trans (by unfold threshold; linarith) (hlarge.trans_le (le_abs_self _))

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeroSignalThrough_eq_raw' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeroSignalThrough_eq_raw

/-- info: 'LegendreConjecture.OneSidedZeros.raw_large_of_exceptional' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.raw_large_of_exceptional
