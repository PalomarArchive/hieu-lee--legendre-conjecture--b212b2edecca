module

public import LegendreConjecture.ShellEnergy
import all LegendreConjecture.WindowEnergy
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A second-moment bound for finite cosine sums from uniform unit-bin mass. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real Finset intervalIntegral

/-- A common row estimate controls both components, with arbitrary real multipliers. -/
theorem trig_energy_of_unit_bins {ι : Type*} (S : Finset ι) (b u d : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) {B : ℝ} (hB : 0 ≤ B)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1, b i) ≤ B) (a : ℝ) :
    (∫ t in a..a + 4, (∑ i ∈ S, b i * d i * cos (t * u i)) ^ 2 +
      (∑ i ∈ S, b i * d i * sin (t * u i)) ^ 2) ≤
        160 * B * ∑ i ∈ S, b i * d i ^ 2 := by
  let c : ℝ := a + 4 / 2
  let w := tentWeight c 4
  let C (t : ℝ) := ∑ i ∈ S, b i * d i * cos (t * u i)
  let D (t : ℝ) := ∑ i ∈ S, b i * d i * sin (t * u i)
  have hw : Continuous w := continuous_tentWeight c 4
  have hC : Continuous C := by dsimp [C]; fun_prop
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hE : Continuous (fun t ↦ w t * (C t ^ 2 + D t ^ 2)) :=
    hw.mul ((hC.pow 2).add (hD.pow 2))
  have hrow (i : ι) (hi : i ∈ S) :
      (∑ j ∈ S, b j * |∫ t in c - 4..c + 4, w t * cos (t * (u i - u j))|) ≤ 160 * B := by
    have h := tent_rows_of_bins S b u hb (R := 1) le_rfl hB
      (by simpa only [div_one] using hbin) a 4 (by norm_num) i hi
    simpa only [div_one, ← mul_assoc, show (4 : ℝ) * 40 = 160 by norm_num] using h
  have ha : a ≤ a + 4 := le_add_of_nonneg_right (by norm_num)
  change (∫ t in a..a + 4, C t ^ 2 + D t ^ 2) ≤ _
  calc
    _ ≤ ∫ t in a..a + 4, w t * (C t ^ 2 + D t ^ 2) := by
      apply integral_mono_on (f := fun t ↦ C t ^ 2 + D t ^ 2) ha
        (((hC.pow 2).add (hD.pow 2)).intervalIntegrable _ _) (hE.intervalIntegrable _ _)
      intro t ht
      have hwt : 1 ≤ w t := one_le_tentWeight (by norm_num)
        ⟨by dsimp [c]; linarith [ht.1], by dsimp [c]; linarith [ht.2]⟩
      exact le_mul_of_one_le_left (by positivity) hwt
    _ ≤ ∫ t in c - 4..c + 4, w t * (C t ^ 2 + D t ^ 2) := by
      apply integral_mono_interval (by dsimp [c]; linarith) ha (by dsimp [c]; linarith)
      · exact Filter.Eventually.of_forall fun t ↦
          mul_nonneg (tentWeight_nonneg c 4 t) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      · exact hE.intervalIntegrable _ _
    _ ≤ _ := weighted_trig_moment_le S b u d w hw (160 * B) hb hrow

/-- A uniform unit-bin mass bound controls cosine energy on every window of length four. -/
theorem cosine_energy_of_unit_bins {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) {B : ℝ} (hB : 0 ≤ B)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1, b i) ≤ B) (a : ℝ) :
    (∫ t in a..a + 4, (∑ i ∈ S, b i * Real.cos (t * u i)) ^ 2) ≤
      160 * B * ∑ i ∈ S, b i := by
  have h := trig_energy_of_unit_bins S b u (fun _ ↦ 1) hb hB hbin a
  simp only [mul_one, one_pow] at h
  refine le_trans ?_ h
  apply integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  exact fun t _ ↦ le_add_of_nonneg_right (sq_nonneg _)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cosine_energy_of_unit_bins' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cosine_energy_of_unit_bins
