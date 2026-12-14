module

public import LegendreConjecture.CosineVertical
import all LegendreConjecture.ExactCosineCriterion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The integral of the difference of translates in the cosine criterion. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

open Filter MeasureTheory OneSidedZeros Real Set
open scoped Topology

private theorem integral_cos_unit_box (x z : ℝ) :
    (∫ t in (x - 1)..(x + 1), cos (t * z)) = 2 * sinc z * cos (x * z) := by
  by_cases hz : z = 0
  · subst z
    simp only [mul_zero, cos_zero, sinc_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [intervalIntegral.integral_comp_mul_right cos hz, integral_cos, smul_eq_mul, sin_sub_sin,
      show ((x + 1) * z - (x - 1) * z) / 2 = z by ring,
      show ((x + 1) * z + (x - 1) * z) / 2 = x * z by ring, sinc_of_ne_zero hz]
    simp only [div_eq_mul_inv]
    ring

private theorem K_integral_unit_box (n : ℕ) (x : ℝ) :
    (∫ t in (x - 1)..(x + 1), K n t) =
      2 * ∫ z in (0 : ℝ)..1, verticalProfile n z * sinc z * cos (x * z) := by
  have hprofile := verticalProfile_continuous n
  have hc : Continuous (fun p : ℝ × ℝ ↦ verticalProfile n p.2 * cos (p.1 * p.2)) :=
    (hprofile.comp continuous_snd).mul (continuous_cos.comp (continuous_fst.mul continuous_snd))
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ verticalProfile n p.2 * cos (p.1 * p.2))
      (uIoc (x - 1) (x + 1) ×ˢ uIoc (0 : ℝ) 1) :=
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  simp only [K_eq_integral]
  rw [intervalIntegral_intervalIntegral_swap (F := fun t z ↦ verticalProfile n z * cos (t * z))
    hint, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [intervalIntegral.integral_const_mul, integral_cos_unit_box]
  ring

/-- The integral over a zero's tail is a sinc-weighted cosine transform. -/
theorem K_tail_integral (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun V ↦ K n (windowRadius n * V - 1) - K n (windowRadius n * V + 1)) (Ioi γ) ∧
    (∫ V in Ioi γ, K n (windowRadius n * V - 1) - K n (windowRadius n * V + 1)) =
      2 / windowRadius n * ∫ z in (0 : ℝ)..1, verticalProfile n z * sinc z *
        cos (windowRadius n * γ * z) := by
  let w := windowRadius n
  let Δ : ℝ → ℝ := fun V ↦ K n (w * V - 1) - K n (w * V + 1)
  let B : ℝ → ℝ := fun V ↦ ∫ t in (w * V - 1)..(w * V + 1), K n t
  have hw : 0 < w := windowRadius_pos n
  have hK : Continuous (K n) :=
    (uniformBoxConvolutions_preserve_shape (boxWidths_pos n) baseVerticalKernel_shape.1
      baseVerticalKernel_shape.2.1 baseVerticalKernel_shape.2.2).1
  have hlo : Continuous (fun V ↦ K n (w * V - 1)) := hK.comp (by fun_prop)
  have hhi : Continuous (fun V ↦ K n (w * V + 1)) := hK.comp (by fun_prop)
  have hΔ : Continuous Δ := hlo.sub hhi
  have hfinite (H : ℝ) : (∫ V in γ..H, Δ V) = (B γ - B H) / w := by
    dsimp only [Δ, B]
    rw [intervalIntegral.integral_sub (hlo.intervalIntegrable _ _) (hhi.intervalIntegrable _ _),
      intervalIntegral.integral_comp_mul_sub (K n) hw.ne',
      intervalIntegral.integral_comp_mul_add (K n) hw.ne',
      smul_eq_mul, smul_eq_mul, ← mul_sub,
      intervalIntegral.integral_interval_sub_interval_comm (hK.intervalIntegrable _ _)
        (hK.intervalIntegrable _ _) (hK.intervalIntegrable _ _), div_eq_inv_mul]
  have hB : Tendsto B atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall := (Metric.tendsto_nhds.mp (K_tendsto_zero n)) (ε / 3) (div_pos hε (by norm_num))
    obtain ⟨T, hT⟩ := eventually_atTop.1 hsmall
    have hleft : Tendsto (fun H ↦ w * H - 1) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_id.const_mul_atTop hw)
    filter_upwards [hleft.eventually (eventually_ge_atTop T)] with H hH
    have hbox : w * H - 1 ≤ w * H + 1 := by linarith
    rw [dist_zero_right]
    calc
      ‖B H‖ ≤ (ε / 3) * |w * H + 1 - (w * H - 1)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [uIoc_of_le hbox] at ht
        simpa only [dist_zero_right] using (hT t (hH.trans ht.1.le)).le
      _ < ε := by rw [show w * H + 1 - (w * H - 1) = 2 by ring]; norm_num; linarith
  have hlimit : Tendsto (fun H ↦ ∫ V in γ..H, Δ V) atTop (𝓝 (B γ / w)) := by
    simp_rw [hfinite]
    simpa only [sub_zero] using (hB.const_sub (B γ)).div_const w
  have hint : IntegrableOn Δ (Ioi γ) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (B γ / w) γ
      (fun H ↦ (hΔ.intervalIntegrable γ H).1) tendsto_id ?_
    apply hlimit.congr'
    filter_upwards [eventually_ge_atTop γ] with H hH
    apply intervalIntegral.integral_congr
    intro V hV
    rw [uIcc_of_le hH] at hV
    exact (Real.norm_of_nonneg (K_sub_nonneg n (hγ.le.trans hV.1))).symm
  refine ⟨hint, ?_⟩
  change (∫ V in Ioi γ, Δ V) = _
  rw [tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi γ hint tendsto_id) hlimit]
  dsimp only [B, w]
  rw [K_integral_unit_box]
  ring

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.K_tail_integral' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.K_tail_integral
