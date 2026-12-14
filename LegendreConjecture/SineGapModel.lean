module

public import LegendreConjecture.SineExtremizer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Sharpness for bounded densities with a gap on the closed interval `[-1, 1]`. -/

public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real Set
open scoped FourierTransform

private theorem one_le_cap_mul_of_probeKernel_integral_mul {β B : ℝ}
    (hβ : 0 < β) (hu : β < π) {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hcap : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ B)
    (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ x = 0)
    (hmass : (∫ x, probeKernel β x * ρ x) = ∫ x, probeKernel β x) :
    1 ≤ B * (1 - β / π) := by
  let E : Set ℝ := {x | 1 < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
  have hg := probeKernel_integrable hβ hu
  have hprod : Integrable (fun x ↦ probeKernel β x * ρ x) := by
    refine (hg.norm.const_mul B).mono'
      (hg.aestronglyMeasurable.mul hρ.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (ρ x), abs_of_nonneg (hcap x).1, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hcap x).2 (norm_nonneg _)
  have hle :
      (∫ x, probeKernel β x * ρ x) ≤ B * ∫ x in E, max (probeKernel β x) 0 := by
    rw [← integral_indicator hE, ← integral_const_mul]
    refine integral_mono hprod ((hg.pos_part.indicator hE).const_mul B) (fun x ↦ ?_)
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      rw [mul_comm B]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (hcap x).1).trans
        (mul_le_mul_of_nonneg_left (hcap x).2 (le_max_right _ _))
    · have hx' : x ∈ Icc (-1 : ℝ) 1 := abs_le.mp (le_of_not_gt hx)
      simp [indicator_of_notMem hx, hgap x hx']
  rw [hmass, probeKernel_integral hβ hu, probeKernel_leakage hβ hu, ← mul_assoc] at hle
  apply le_of_mul_le_mul_right _ (sin_pos_of_pos_of_lt_pi hβ hu)
  simpa only [one_mul] using hle

/-- A capped density with a closed central gap can match Lebesgue measure on all
integrable tests of the given Fourier bandwidth exactly at and above the threshold. -/
theorem exists_capped_gap_density_iff {β B : ℝ} (hβ : 0 < β) (hu : β < π) (hB : 0 < B) :
    (∃ ρ : ℝ → ℝ, Measurable ρ ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ B) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ρ x = 0) ∧
      ∀ f : ℝ → ℝ, Integrable f →
        (∀ ξ : ℝ, 1 / probePeriod β < |ξ| → 𝓕 (fun x ↦ (f x : ℂ)) ξ = 0) →
        (∫ x, f x * ρ x) = ∫ x, f x) ↔
      1 ≤ B * (1 - β / π) := by
  constructor
  · rintro ⟨ρ, hρ, hcap, hgap, hmass⟩
    exact one_le_cap_mul_of_probeKernel_integral_mul hβ hu hρ hcap hgap
      (hmass _ (probeKernel_integrable hβ hu) fun ξ hξ ↦ probeKernel_bandlimit hβ hu ξ hξ.le)
  · intro hcap
    let E : Set ℝ := {x | 1 < |x|}
    let S := exteriorStrips (probePeriod β)
    let c := (1 - β / π)⁻¹
    let ρ : ℝ → ℝ := (S ∩ E).indicator (fun _ ↦ c)
    have hS : MeasurableSet S := measurableSet_exteriorStrips _
    have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
    have hδ : 0 < 1 - β / π := sub_pos.mpr ((div_lt_one pi_pos).mpr hu)
    have hc : c ≤ B := by simpa only [c, one_div] using (div_le_iff₀ hδ).mpr hcap
    have hP := two_lt_probePeriod hβ hu
    refine ⟨ρ, measurable_const.indicator (hS.inter hE), ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ S ∩ E
      · simp only [ρ, indicator_of_mem hx]
        exact ⟨inv_nonneg.mpr hδ.le, hc⟩
      · simp [ρ, hx, hB.le]
    · intro x hx
      have hnot : x ∉ S ∩ E := fun hm ↦ (not_lt_of_ge (abs_le.mpr hx)) hm.2
      simp [ρ, hnot]
    · intro f hf hband
      have hSae : S ∩ E =ᵐ[volume] S := by
        filter_upwards [exterior_ae_eq] with x hx
        exact ⟨fun hm ↦ hm.1, fun hm ↦
          ⟨hm, hx.mp (exteriorStrips_subset (by linarith) hm)⟩⟩
      have hfrac : 2 / probePeriod β = β / π := by
        unfold probePeriod
        field_simp [hβ.ne', pi_ne_zero]
      calc
        (∫ x, f x * ρ x) = c * ∫ x in S, f x := by
          rw [← setIntegral_congr_set hSae, ← integral_indicator (hS.inter hE),
            ← integral_const_mul]
          apply integral_congr_ae
          refine ae_of_all _ fun x ↦ ?_
          by_cases hx : x ∈ S ∩ E <;> simp [ρ, hx, mul_comm]
        _ = ∫ x, f x := by
          rw [integral_exteriorStrips_of_bandlimit hP hf hband, hfrac, ← mul_assoc]
          simp [c, hδ.ne']

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.exists_capped_gap_density_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exists_capped_gap_density_iff
