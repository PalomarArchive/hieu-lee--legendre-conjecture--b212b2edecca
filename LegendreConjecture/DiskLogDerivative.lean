module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A logarithmic derivative estimate on a zero-free disk. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Metric

/-- A bound on the logarithmic growth of a zero-free function bounds its logarithmic
derivative on the concentric disk of one quarter the radius. -/
theorem disk_log_derivative {g : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 1 ≤ r) (hM : 0 < M)
    (ha : AnalyticOnNhd ℂ g (ball c (4 * r)))
    (hn : ∀ z ∈ ball c (4 * r), g z ≠ 0)
    (hb : ∀ z ∈ ball c (4 * r), Real.log ‖g z‖ - Real.log ‖g c‖ ≤ M)
    {z : ℂ} (hz : ‖z - c‖ ≤ r) : ‖logDeriv g z‖ ≤ 4 * M := by
  have hr₀ : 0 < r := by linarith
  have hR : 0 < 4 * r := by positivity
  have hc : c ∈ ball c (4 * r) := mem_ball_self hR
  have hd : DifferentiableOn ℂ (logDeriv g) (ball c (4 * r)) := by
    intro w hw
    exact ((ha w hw).deriv.div (ha w hw) (hn w hw)).differentiableAt.differentiableWithinAt
  obtain ⟨F, hFc, hF⟩ := hd.isExactOn_ball.with_val_at c 0
  have hFd : DifferentiableOn ℂ F (ball c (4 * r)) :=
    fun w hw ↦ (hF w hw).differentiableAt.differentiableWithinAt
  have hconstant : ∀ w ∈ ball c (4 * r),
      HasDerivAt (fun u ↦ g u * Complex.exp (-F u)) 0 w := by
    intro w hw
    have he := (Complex.hasDerivAt_exp (-F w)).comp w (hF w hw).neg
    change HasDerivAt (fun u ↦ Complex.exp (-F u)) _ w at he
    have hcancel : g w * logDeriv g w = deriv g w := by
      rw [logDeriv_apply, mul_comm, div_mul_cancel₀ _ (hn w hw)]
    have hzero : deriv g w * Complex.exp (-F w) +
        g w * (Complex.exp (-F w) * -logDeriv g w) = 0 := by
      rw [← hcancel]
      ring
    simpa only [hzero] using (ha w hw).differentiableAt.hasDerivAt.fun_mul he
  have hre : ∀ w ∈ ball c (4 * r), (F w).re ≤ M := by
    intro w hw
    have he := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball c (4 * r)).isPreconnected
      (fun u hu ↦ (hconstant u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hconstant u hu).deriv) hw hc
    have hlog := congrArg (fun a : ℂ ↦ Real.log ‖a‖) he
    simp only [hFc, neg_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_exp,
      Real.log_mul (norm_ne_zero_iff.mpr (hn w hw)) (Real.exp_pos _).ne',
      Real.log_exp, Complex.neg_re] at hlog
    linarith [hb w hw]
  have htranslate : Set.MapsTo (fun u : ℂ ↦ u + c) (ball 0 (4 * r)) (ball c (4 * r)) := by
    intro u hu
    simpa [mem_ball_iff_norm] using hu
  have htranslated : DifferentiableOn ℂ (fun u ↦ F (u + c)) (ball 0 (4 * r)) := by
    intro u hu
    exact ((hF (u + c) (htranslate hu)).differentiableAt.comp u
      ((differentiableAt_id (𝕜 := ℂ) (x := u)).add_const c)).differentiableWithinAt
  have hbound : ∀ w : ℂ, ‖w - c‖ ≤ 2 * r → ‖F w‖ ≤ 2 * M := by
    intro w hw
    have hsmall : ‖w - c‖ < 4 * r := by linarith
    have h := Complex.borelCaratheodory_zero hM htranslated
      (fun u hu ↦ hre (u + c) (htranslate hu)) hR
      (mem_ball_zero_iff.mpr hsmall) (by simpa using hFc)
    rw [sub_add_cancel] at h
    refine h.trans ((div_le_iff₀ (sub_pos.mpr hsmall)).2 ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hnear : closedBall z r ⊆ closedBall c (2 * r) := by
    intro w hw
    have hw' := mem_closedBall_iff_norm.mp hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w z c
    exact mem_closedBall_iff_norm.mpr (by linarith)
  have hinside : closedBall z r ⊆ ball c (4 * r) :=
    hnear.trans (closedBall_subset_ball (by linarith))
  have hCauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr₀
    (hFd.diffContOnCl_ball hinside) (C := 2 * M) fun w hw ↦
      hbound w (mem_closedBall_iff_norm.mp (hnear (sphere_subset_closedBall hw)))
  rw [(hF z (hinside (mem_closedBall_self hr₀.le))).deriv] at hCauchy
  calc
    ‖logDeriv g z‖ ≤ 2 * M / r := hCauchy
    _ ≤ 2 * M := (div_le_iff₀ hr₀).2 (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * M by positivity))
    _ ≤ 4 * M := by linarith

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.disk_log_derivative' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.disk_log_derivative
