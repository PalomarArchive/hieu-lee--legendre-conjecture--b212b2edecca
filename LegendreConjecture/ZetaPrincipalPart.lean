module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected

/-! The local principal part of the negative logarithmic derivative of `ζ`. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Filter Set
open scoped Topology

/-- The pole at one removed by analytic continuation. -/
@[expose] noncomputable def regularZeta :=
  Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1

theorem regularZeta_near {p : ℂ} (hp : p ≠ 1) :
    regularZeta =ᶠ[𝓝 p] fun z ↦ (z - 1) * riemannZeta z := by
  filter_upwards [eventually_ne_nhds hp] with z hz using Function.update_of_ne hz ..

theorem analytic_regularZeta (p : ℂ) : AnalyticAt ℂ regularZeta p := by
  rcases eq_or_ne p 1 with rfl | hp
  · refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
      refine DifferentiableAt.congr_of_eventuallyEq
        ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) z).mul
          (differentiableAt_riemannZeta hz)) ?_
      filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw ..
    · simpa only [regularZeta, continuousAt_update_same] using riemannZeta_residue_one
  · exact ((analyticAt_id.fun_sub analyticAt_const).fun_mul
      (analyticOn_riemannZeta p (by simpa using hp))).congr (regularZeta_near hp).symm

/-- Near `p`, `-ζ′/ζ` has an analytic remainder after subtracting its simple principal part. -/
theorem zeta_principal_part (p : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      (fun z ↦ -deriv riemannZeta z / riemannZeta z) =ᶠ[𝓝[≠] p]
        (fun z ↦ (if p = 1 then (1 : ℂ) else -(analyticOrderNatAt riemannZeta p : ℂ)) /
          (z - p) + g z) := by
  have hshift (c z : ℂ) : logDeriv (fun w : ℂ ↦ w - c) z = 1 / (z - c) := by
    simp [logDeriv_apply]
  rcases eq_or_ne p 1 with rfl | hp
  · let u := regularZeta
    have hu_ne : u 1 ≠ 0 := by simp [u, regularZeta]
    have hu : AnalyticAt ℂ u 1 := analytic_regularZeta 1
    have hfactor : riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)] fun z ↦ u z / (z - 1) := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
      rw [eq_div_iff (sub_ne_zero.mpr hz)]
      simp [u, regularZeta, Function.update_of_ne hz, mul_comm]
    refine ⟨fun z ↦ -logDeriv u z, (hu.deriv.div hu hu_ne).neg, ?_⟩
    filter_upwards [logDeriv_congr_nhdsNE hfactor, self_mem_nhdsWithin,
      (hu.continuousAt.eventually_ne hu_ne).filter_mono nhdsWithin_le_nhds,
      hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hzlog (hz : z ≠ 1) hzunit hza
    have hshift_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) z := by fun_prop
    have heq := hzlog.trans (logDeriv_fun_div z hzunit (sub_ne_zero.mpr hz)
      hza.differentiableAt hshift_diff)
    rw [neg_div, ← logDeriv_apply, heq, hshift, neg_sub]
    simp [sub_eq_add_neg]
  · have hp_mem : p ∈ ({1}ᶜ : Set ℂ) := by simpa using hp
    have ha := analyticOn_riemannZeta p hp_mem
    have hfinite : analyticOrderAt riemannZeta p ≠ ⊤ := by
      intro htop
      have hconnected : IsConnected ({1}ᶜ : Set ℂ) :=
        isConnected_compl_singleton_of_one_lt_rank (by simp) 1
      have heq := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hconnected.isPreconnected hp_mem (analyticOrderAt_eq_top.mp htop)
      have hzero : riemannZeta 0 = 0 := heq (by simp)
      norm_num [riemannZeta_zero] at hzero
    obtain ⟨u, hu, hu_ne, hfactor⟩ := (ha.analyticOrderNatAt_eq_iff hfinite).mp rfl
    let m := analyticOrderNatAt riemannZeta p
    have hfactor' : riemannZeta =ᶠ[𝓝 p] fun z ↦ (z - p) ^ m * u z := by
      filter_upwards [hfactor] with z hz
      simpa only [m, smul_eq_mul] using hz
    refine ⟨fun z ↦ -logDeriv u z, (hu.deriv.div hu hu_ne).neg, ?_⟩
    filter_upwards [(logDeriv_congr_nhds hfactor').filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin, (hu.continuousAt.eventually_ne hu_ne).filter_mono nhdsWithin_le_nhds,
      hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hzlog (hz : z ≠ p) hzunit hza
    have hshift_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w - p) z := by fun_prop
    have heq := hzlog.trans (logDeriv_fun_mul z (pow_ne_zero m (sub_ne_zero.mpr hz)) hzunit
      (hshift_diff.pow m) hza.differentiableAt)
    simp only [ite_eq_right hp, neg_div, ← logDeriv_apply, heq, logDeriv_fun_pow hshift_diff,
      hshift, mul_one_div, neg_add_rev, add_comm, m]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeta_principal_part' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeta_principal_part
