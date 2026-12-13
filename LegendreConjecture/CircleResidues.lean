module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-! A weighted residue formula for finitely many simple poles inside a circle. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Metric Complex
open scoped Topology Real

/-- Integrate a function with prescribed simple principal parts against an analytic weight. -/
theorem circle_residues {c : ℂ} {R : ℝ} (hR : 0 < R) (S : Finset ℂ) (f W b : ℂ → ℂ)
    (hS : ∀ p ∈ S, p ∈ ball c R)
    (hf : ∀ z ∈ closedBall c R, z ∉ S → AnalyticAt ℂ f z)
    (hw : ∀ z, AnalyticAt ℂ W z)
    (hp : ∀ p ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      f =ᶠ[𝓝[≠] p] (fun z ↦ b p / (z - p) + g z)) :
    (∮ z in C(c, R), f z * W z) = (2 * π * I) * ∑ p ∈ S, b p * W p := by
  classical
  choose g hg heq using hp
  let pole (p z : ℂ) := b p / (z - p)
  let remainder (z : ℂ) :=
    if hz : z ∈ S then g z hz z - ∑ p ∈ S.erase z, pole p z
    else f z - ∑ p ∈ S, pole p z
  have hpole (p z : ℂ) (hz : z ≠ p) : AnalyticAt ℂ (pole p) z :=
    analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr hz)
  have havoid {T : Finset ℂ} {z : ℂ} (hz : z ∉ T) : ∀ᶠ x in 𝓝 z, x ∉ T :=
    T.isClosed.isOpen_compl.mem_nhds hz
  have hrem : AnalyticOnNhd ℂ remainder (closedBall c R) := by
    intro z hz
    by_cases hzS : z ∈ S
    · refine ((hg z hzS).fun_sub ((S.erase z).analyticAt_fun_sum
        (fun p hp' ↦ hpole p z (Finset.mem_erase.mp hp').1.symm))).congr ?_
      apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
      · filter_upwards [heq z hzS,
          (havoid (Finset.notMem_erase z S)).filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin (s := ({z} : Set ℂ)ᶜ) (a := z)] with x hx hxErase hxz
        have hxS : x ∉ S := fun h ↦ hxErase (Finset.mem_erase.mpr ⟨hxz, h⟩)
        change f x = pole z x + g z hzS x at hx
        simp only [remainder, dite_eq_right hxS, ← S.sum_erase_add (fun p ↦ pole p x) hzS, hx]
        rw [add_comm (pole z x), add_sub_add_right_eq_sub]
      · simp only [remainder, dite_eq_left hzS]
    · refine ((hf z hz hzS).fun_sub (S.analyticAt_fun_sum
        (fun p hp' ↦ hpole p z (fun h ↦ hzS (h ▸ hp'))))).congr ?_
      filter_upwards [havoid hzS] with x hx
      simp only [remainder, dite_eq_right hx]
  have hboundary {z : ℂ} (hz : z ∈ sphere c R) : z ∉ S :=
    fun hzS ↦ Set.disjoint_left.mp sphere_disjoint_ball hz (hS z hzS)
  let weightedPole (p z : ℂ) := pole p z * W z
  have hweighted (p : ℂ) (hp' : p ∈ S) : ContinuousOn (weightedPole p) (sphere c R) := by
    intro z hz
    have hzp : z ≠ p := fun h ↦ hboundary hz (h ▸ hp')
    exact ((hpole p z hzp).fun_mul (hw z)).continuousAt.continuousWithinAt
  have hremW : AnalyticOnNhd ℂ (fun z ↦ remainder z * W z) (closedBall c R) :=
    fun z hz ↦ (hrem z hz).fun_mul (hw z)
  have hzero : (∮ z in C(c, R), remainder z * W z) = 0 :=
    (hremW.differentiableOn.diffContOnCl_ball Set.Subset.rfl).circleIntegral_eq_zero hR.le
  have hW : Differentiable ℂ W := fun z ↦ (hw z).differentiableAt
  have hres (p : ℂ) (hp' : p ∈ S) :
      (∮ z in C(c, R), weightedPole p z) = (2 * π * I) * (b p * W p) := by
    have hC := hW.differentiableOn.circleIntegral_sub_inv_smul (hS p hp')
    simp only [smul_eq_mul] at hC
    simp only [weightedPole, pole, div_eq_mul_inv, mul_assoc, circleIntegral.integral_const_mul, hC]
    ac_rfl
  calc
    (∮ z in C(c, R), f z * W z) =
        ∮ z in C(c, R), remainder z * W z + ∑ p ∈ S, weightedPole p z := by
      refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
      simp only [weightedPole, ← Finset.sum_mul, ← add_mul, remainder, dite_eq_right (hboundary hz),
        sub_add_cancel]
    _ = ∮ z in C(c, R), ∑ p ∈ S, weightedPole p z := by
      rw [circleIntegral.integral_add, hzero, zero_add]
      · exact (hremW.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le
      · exact (continuousOn_finsetSum S hweighted).circleIntegrable hR.le
    _ = (2 * π * I) * ∑ p ∈ S, b p * W p := by
      rw [circleIntegral.integral_fun_sum (fun p hp' ↦ (hweighted p hp').circleIntegrable hR.le),
        Finset.mul_sum]
      exact Finset.sum_congr rfl hres

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.circle_residues' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.circle_residues
