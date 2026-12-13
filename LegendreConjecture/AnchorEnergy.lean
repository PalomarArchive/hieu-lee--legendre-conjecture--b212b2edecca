module

public import LegendreConjecture.ZeroBands
import LegendreConjecture.CosineEnergy
import LegendreConjecture.LogAnchorSpacing
import LegendreConjecture.SeparatedEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discrete mean square over all the square centers at a common height. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset Real ExactCosineCriterion

/-- The derivative costs at most the square of the maximum frequency in the energy
estimate. The squared sampling radius cancels that cost. -/
theorem anchor_energy {N : ℕ} (hN : 1 ≤ N) {B : ℝ} (hB : 0 ≤ B)
    (h : UnitMass (32 * N) B) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 32 * N) :
    (∑ n ∈ Ico N (2 * N), C n v ^ 2) ≤ 1400000 * (N : ℝ)^2 * B^2 := by
  let S := positiveZeros v
  let F (t : ℝ) := ∑ z ∈ S, zeroMass z * cos (t * z.im)
  let G (t : ℝ) := ∑ z ∈ S, zeroMass z * (-z.im) * sin (t * z.im)
  let x (n : ℕ) := log (squareCenter n)
  let a := x N
  let r := 1 / (4 * (N : ℝ))
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < 4 * N)).mpr (by linarith)
  have hf (t : ℝ) : HasDerivAt F (G t) t := by
    unfold F G
    apply HasDerivAt.fun_sum
    intro z _
    convert (((hasDerivAt_id' t).mul_const z.im).cos.const_mul (zeroMass z)) using 1
    ring
  have hg : Continuous G := by unfold G; fun_prop
  have hp := separated_energy (Ico N (2 * N)) x F G (a := a) hr hf hg
    (fun _ hm ↦ by
      obtain ⟨hl,hu⟩ := log_anchor_location hN hm
      exact ⟨hl, (add_le_add le_rfl hr1).trans hu⟩)
    (fun _ hi _ hj hij ↦ log_anchor_spacing hN hi hj hij)
  have hsub : S ⊆ positiveZeros (32 * N) := positiveZeros_mono hv'
  have hm (z : ℂ) (hz : z ∈ S) : 0 ≤ z.im ∧ z.im ≤ v :=
    ⟨(mem_positiveZeros.mp hz).2.1.le, (mem_positiveZeros.mp hz).2.2⟩
  have hs : (∑ z ∈ S, zeroMass z) ≤ 33 * N * B :=
    (h.band hB S hsub hv hm).trans (mul_le_mul_of_nonneg_right (by linarith) hB)
  let M := 160 * B * (33 * N * B)
  have hF : (∫ t in a..a + 4, F t ^ 2) ≤ M :=
    (cosine_energy_of_unit_bins S zeroMass Complex.im (fun z _ ↦ zeroMass_nonneg z)
      hB (h S hsub) a).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hG : (∫ t in a..a + 4, G t ^ 2) ≤ (32 * (N : ℝ))^2 * M := by
    have ht := trig_energy_of_unit_bins S zeroMass Complex.im (fun z ↦ -z.im)
      (fun z _ ↦ zeroMass_nonneg z) hB (h S hsub) a
    have he : (∑ z ∈ S, zeroMass z * (-z.im)^2) ≤ 33 * N * B * (32 * (N : ℝ))^2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro z hz
      rw [neg_sq]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hm z hz).1 ((hm z hz).2.trans hv') _) (zeroMass_nonneg z)
    refine le_trans ?_ (ht.trans ((mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 160 * B)).trans_eq (by unfold M; ring)))
    unfold G
    apply intervalIntegral.integral_mono_on (by linarith)
      ((hg.pow 2).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact fun _ _ ↦ le_add_of_nonneg_left (sq_nonneg _)
  have hc (n : ℕ) : C n v = F (x n) := by
    unfold C F x
    exact sum_congr rfl fun z _ ↦ by rw [mul_comm z.im]; rfl
  simp_rw [hc]
  apply le_of_mul_le_mul_left _ hr
  refine hp.trans ((add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num))
    (mul_le_mul_of_nonneg_left hG (sq_nonneg _))).trans ?_)
  unfold r M
  field_simp
  nlinarith [sq_nonneg B]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.anchor_energy' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.anchor_energy
