module

public import LegendreConjecture.AnchorEnergy
public import LegendreConjecture.AverageEnergy
import all LegendreConjecture.DyadicCancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A square-logarithmic bound for the entire dyadic energy of the signed averages. -/

public section

namespace LegendreConjecture.OneSidedZeros

open ExactCosineCriterion Filter Finset Real

theorem average_block_energy {N : ℕ} (hN : 1 ≤ N) {B : ℝ} (hB : 0 ≤ B)
    (h : UnitMass (32 * N) B) :
    (∑ n ∈ Ico N (2 * N), cutoffAverage n ^ 2) ≤ 44800000 * B^2 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have ht : (0 : ℝ) ≤ 32 * N := by positivity
  have hi := fun n ↦ raw_sq_integrable n _ ht
  apply le_of_mul_le_mul_left _ (pow_pos hn 3)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ Ico N (2 * N), ∫ v in (0 : ℝ)..32 * N, C n v ^ 2 :=
      sum_le_sum fun _ hmem ↦ average_energy hN hmem
    _ = ∫ v in (0 : ℝ)..32 * N, ∑ n ∈ Ico N (2 * N), C n v ^ 2 := by
      rw [intervalIntegral.integral_finsetSum (fun n _ ↦ hi n)]
    _ ≤ ∫ _ in (0 : ℝ)..32 * N, 1400000 * (N : ℝ)^2 * B^2 := by
      apply intervalIntegral.integral_mono_on ht _ intervalIntegrable_const
      · exact fun _ hv ↦ anchor_energy hN hB h hv.1 hv.2
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
        exact MeasureTheory.integrable_finsetSum _ fun n _ ↦ (hi n).1
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Every anchor is included in the sum, with no assumption about the critical line. -/
theorem average_energy_log_sq :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ico N (2 * N), cutoffAverage n ^ 2) ≤ K * (log N)^2 := by
  obtain ⟨A,hA,ha⟩ := eventually_unitMass
  have ha0 : 0 < A := by linarith
  refine ⟨44800000 * A^2, by positivity, ?_⟩
  filter_upwards [ha, eventually_ge_atTop (1 : ℕ)] with N h hn
  exact (average_block_energy hn (zero_le_one.trans h.1) h.2).trans_eq (by ring)

/-- At most O(log² N) signed averages can exceed a fixed positive threshold in magnitude. -/
theorem average_exception_count {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ S ⊆ Ico N (2 * N),
      (∀ n ∈ S, δ ≤ |cutoffAverage n|) → (S.card : ℝ) ≤ K * (log N)^2 := by
  obtain ⟨A,hA,ha⟩ := average_energy_log_sq
  refine ⟨A / δ^2, by positivity, ?_⟩
  filter_upwards [ha] with N h
  intro S hS hlarge
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _ ∈ S, δ^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, cutoffAverage n ^ 2 := by
      apply sum_le_sum
      intro n hn
      exact sq_le_sq.mpr (by rw [abs_of_pos hd]; exact hlarge n hn)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ sq_nonneg _)).trans h

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.average_energy_log_sq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.average_energy_log_sq

/-- info: 'LegendreConjecture.OneSidedZeros.average_exception_count' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.average_exception_count
