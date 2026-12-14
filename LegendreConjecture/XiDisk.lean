module

public import LegendreConjecture.DiskLogDerivative
public import LegendreConjecture.RemoveZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An estimate for the difference of logarithmic derivatives after removing nearby zeros. -/

public section

namespace ZetaPrimeTrap

open Metric Set
open scoped BigOperators

private theorem norm_logDeriv_le_div_radius {g : ℂ → ℂ} {r A : ℝ}
    (hr : 0 < r) (hA : 0 < A) (ha : ∀ z, AnalyticAt ℂ g z)
    (hn : ∀ z ∈ ball 0 (4 * r), g z ≠ 0)
    (hb : ∀ z ∈ ball 0 (4 * r), Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖logDeriv g z‖ ≤ 4 * A / r := by
  let scale (w : ℂ) := w * (r : ℂ)
  have hrC : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hscale (w : ℂ) : AnalyticAt ℂ scale w := analyticAt_id.mul analyticAt_const
  have hmaps : MapsTo scale (ball 0 (4 * 1)) (ball 0 (4 * r)) := by
    intro w hw
    simp only [mem_ball_zero_iff, mul_one] at hw
    rw [mem_ball_zero_iff, show ‖scale w‖ = ‖w‖ * r by rw [norm_mul, hrC]]
    exact mul_lt_mul_of_pos_right hw hr
  have ha' : AnalyticOnNhd ℂ (g ∘ scale) (ball 0 (4 * 1)) :=
    fun w _ ↦ (ha (scale w)).comp (hscale w)
  let w := z / (r : ℂ)
  have hw : ‖w - 0‖ ≤ 1 := by
    simpa only [w, sub_zero, norm_div, hrC, div_le_iff₀ hr, one_mul] using hz
  have hbound := LegendreConjecture.OneSidedZeros.disk_log_derivative le_rfl hA ha'
    (fun u hu ↦ hn (scale u) (hmaps hu))
    (fun u hu ↦ by simpa [Function.comp_apply, scale] using hb (scale u) (hmaps hu)) hw
  have hderiv : deriv scale w = (r : ℂ) := by simp [scale]
  have hwz : scale w = z := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [logDeriv_comp (ha (scale w)).differentiableAt (hscale w).differentiableAt,
    hderiv, hwz, norm_mul, hrC] at hbound
  exact (le_div_iff₀ hr).mpr hbound

/-- After subtracting the contributions of zeros in the disk of radius `4 * r`, the
remaining difference of logarithmic derivatives is controlled by the outer growth bound. -/
theorem logDeriv_disk_difference {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z)
    (h0 : f 0 ≠ 0) {r M : ℝ} (hr : 1 ≤ r) (hM : 0 < M)
    (hg : ∀ z : ℂ, ‖z‖ = 8 * r → ‖f z‖ ≤ Real.exp M)
    (S : Finset ℂ) (hS : ∀ z : ℂ, z ∈ S ↔ f z = 0 ∧ ‖z‖ ≤ 4 * r)
    {s : ℂ} (hs : f s ≠ 0) (hsr : ‖s‖ ≤ r / 2) :
    ‖logDeriv f s - logDeriv f 0 -
      ∑ p ∈ S, (analyticOrderNatAt f p : ℂ) * ((s - p)⁻¹ + p⁻¹)‖ ≤
      16 * (M + |Real.log ‖f 0‖|) / r ^ 2 * ‖s‖ := by
  have hr₀ : 0 < r := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨g, ha, hgS, he⟩ := LegendreConjecture.OneSidedZeros.remove_zeros f hf h0 S
  have hn (z : ℂ) (hz : z ∈ ball 0 (4 * r)) : g z ≠ 0 := by
    by_cases hfz : f z = 0
    · exact hgS z ((hS z).mpr ⟨hfz, (mem_ball_zero_iff.mp hz).le⟩)
    · intro hgz
      exact hfz (by rw [he z, hgz, mul_zero])
  let P (z : ℂ) : ℝ := ∏ p ∈ S, ‖z - p‖ ^ analyticOrderNatAt f p
  have hfactor (z : ℂ) : ‖f z‖ = P z * ‖g z‖ := by
    simp only [he z, Complex.norm_mul, Complex.norm_prod, Complex.norm_pow, P]
  have hne : P 0 ≠ 0 ∧ ‖g 0‖ ≠ 0 := by
    simpa only [hfactor, mul_ne_zero_iff] using (norm_ne_zero_iff.mpr h0)
  have hP₀ : 0 < P 0 :=
    lt_of_le_of_ne (Finset.prod_nonneg fun p _ ↦ pow_nonneg (norm_nonneg _) _) hne.1.symm
  have hsphere (z : ℂ) (hz : z ∈ sphere 0 (8 * r)) : ‖g z‖ ≤ Real.exp M / P 0 := by
    have hzn : ‖z‖ = 8 * r := by simpa using mem_sphere_iff_norm.mp hz
    have hP : P 0 ≤ P z := by
      refine Finset.prod_le_prod₀ (fun p _ ↦ pow_nonneg (norm_nonneg _) _) fun p hp ↦ ?_
      apply pow_le_pow_left₀ (norm_nonneg _)
      have htriangle := norm_sub_le_norm_sub_add_norm_sub z p 0
      simp only [sub_zero, zero_sub, norm_neg] at htriangle ⊢
      linarith only [hzn, ((hS p).mp hp).2, htriangle]
    apply (le_div_iff₀ hP₀).mpr
    calc
      ‖g z‖ * P 0 ≤ ‖g z‖ * P z := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖f z‖ := by rw [hfactor z, mul_comm]
      _ ≤ Real.exp M := hg z hzn
  let A := M + |Real.log ‖f 0‖|
  have hA : 0 < A := add_pos_of_pos_of_nonneg hM (abs_nonneg _)
  have hb (z : ℂ) (hz : z ∈ ball 0 (4 * r)) : Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A := by
    have hd : Differentiable ℂ g := fun w ↦ (ha w).differentiableAt
    have hbound : ‖g z‖ ≤ Real.exp M / P 0 :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl
        (fun w hw ↦ hsphere w (frontier_ball_subset_sphere hw))
        (subset_closure (ball_subset_ball (by linarith only [hr₀]) hz))
    have hlog := Real.log_le_log (norm_pos_iff.mpr (hn z hz)) hbound
    rw [Real.log_div (Real.exp_pos _).ne' hne.1, Real.log_exp] at hlog
    have hlog₀ : Real.log ‖f 0‖ = Real.log (P 0) + Real.log ‖g 0‖ := by
      rw [hfactor 0, Real.log_mul hne.1 hne.2]
    dsimp [A]
    linarith only [hlog, hlog₀, neg_le_abs (Real.log ‖f 0‖)]
  have hd (z : ℂ) (hz : z ∈ ball 0 (4 * r)) : DifferentiableAt ℂ (logDeriv g) z :=
    ((ha z).deriv.div (ha z) (hn z hz)).differentiableAt
  have hderiv (z : ℂ) (hz : z ∈ closedBall 0 (r / 2)) :
      ‖deriv (logDeriv g) z‖ ≤ 8 * A / r ^ 2 := by
    have hnear : closedBall z (r / 2) ⊆ closedBall 0 r := by
      intro w hw
      rw [mem_closedBall_iff_norm] at hw hz ⊢
      linarith only [norm_sub_le_norm_sub_add_norm_sub w z 0, hw, hz]
    have hinside : closedBall z (r / 2) ⊆ ball 0 (4 * r) :=
      hnear.trans (closedBall_subset_ball (by linarith only [hr₀]))
    have hd' : DifferentiableOn ℂ (logDeriv g) (ball 0 (4 * r)) :=
      fun w hw ↦ (hd w hw).differentiableWithinAt
    calc
      ‖deriv (logDeriv g) z‖ ≤ (4 * A / r) / (r / 2) :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr₀)
          (hd'.diffContOnCl_ball hinside) fun w hw ↦
            norm_logDeriv_le_div_radius hr₀ hA ha hn hb
              (mem_closedBall_zero_iff.mp (hnear (sphere_subset_closedBall hw)))
      _ = 8 * A / r ^ 2 := by field_simp; ring
  have hdiff : ‖logDeriv g s - logDeriv g 0‖ ≤ 8 * A / r ^ 2 * ‖s‖ := by
    simpa only [sub_zero] using
      (convex_closedBall (0 : ℂ) (r / 2)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ hd z (closedBall_subset_ball (by linarith only [hr₀]) hz)) hderiv
        (mem_closedBall_self (half_pos hr₀).le) (mem_closedBall_zero_iff.mpr hsr)
  have hexpand (z : ℂ) (hz : f z ≠ 0) :
      logDeriv f z = logDeriv g z +
        ∑ p ∈ S, (analyticOrderNatAt f p : ℂ) * (z - p)⁻¹ := by
    let factors (p w : ℂ) := (w - p) ^ analyticOrderNatAt f p
    have hfactors (p : ℂ) : DifferentiableAt ℂ (fun w : ℂ ↦ w - p) z :=
      differentiableAt_id.sub_const p
    have hne' (p : ℂ) (hp : p ∈ S) : factors p z ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr (fun hzp ↦ hz (hzp ▸ ((hS p).mp hp).1)))
    have hdiff' : ∀ p ∈ S, DifferentiableAt ℂ (factors p) z := fun p _ ↦ (hfactors p).pow _
    have hprod : (∏ p ∈ S, factors p) z ≠ 0 := by
      rw [Finset.prod_apply]
      exact Finset.prod_ne_zero_iff.mpr hne'
    have hgz : g z ≠ 0 := fun h ↦ hz (by rw [he z, h, mul_zero])
    have hfg : f = (∏ p ∈ S, factors p) * g := by
      funext w
      simpa only [Pi.mul_apply, Finset.prod_apply, factors] using he w
    conv_lhs => rw [hfg, logDeriv_mul z hprod hgz (.finsetProd hdiff') (ha z).differentiableAt,
      logDeriv_prod hne' hdiff', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change logDeriv (fun w : ℂ ↦ (w - p) ^ analyticOrderNatAt f p) z = _
    rw [logDeriv_fun_pow (hfactors p)]
    simp [logDeriv_apply]
  have hsum :
      (∑ p ∈ S, (analyticOrderNatAt f p : ℂ) * (s - p)⁻¹) -
        (∑ p ∈ S, (analyticOrderNatAt f p : ℂ) * (0 - p)⁻¹) =
      ∑ p ∈ S, (analyticOrderNatAt f p : ℂ) * ((s - p)⁻¹ + p⁻¹) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [mul_add, sub_eq_add_neg]
  rw [hexpand s hs, hexpand 0 h0, ← hsum]
  calc
    _ = ‖logDeriv g s - logDeriv g 0‖ := by
      congr 1
      ring
    _ ≤ 8 * A / r ^ 2 * ‖s‖ := hdiff
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hA.le)
        (sq_nonneg r)) (norm_nonneg s)

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.logDeriv_disk_difference' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.logDeriv_disk_difference
