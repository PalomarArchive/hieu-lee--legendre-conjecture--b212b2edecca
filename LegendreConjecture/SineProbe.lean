module

public import LegendreConjecture.OneSidedZeros
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sine-weighted cutoff kernel and the periodic bands where it is positive. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real Set

def probeKernel (β u : ℝ) : ℝ := (∫ t in (0 : ℝ)..β, sin (β - t) * cos (t * u)) / π

def probePeriod (β : ℝ) : ℝ := 2 * π / β

variable {β : ℝ}

theorem continuous_probeKernel (β : ℝ) : Continuous (probeKernel β) := by
  unfold probeKernel
  apply Continuous.div_const
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u t ↦ sin (β - t) * cos (t * u)) (by unfold Function.uncurry; fun_prop) 0 β

private theorem hasDerivAt_kernel (u t : ℝ) :
    HasDerivAt (kernel u) (cos (t * u) / π) t := by
  by_cases h : u = 0
  · subst u
    change HasDerivAt (fun x ↦ kernel 0 x) (cos (t * 0) / π) t
    simpa [kernel, id] using (hasDerivAt_id t).div_const π
  · rw [show kernel u = (fun x ↦ sin (x * u) / (π * u)) from
        funext (kernel_eq_sin_div h)]
    have hd := ((hasDerivAt_sin (t * u)).comp t ((hasDerivAt_id t).mul_const u)).div_const
      (π * u)
    simpa only [Function.comp_def, id, one_mul, mul_div_mul_right _ _ h] using hd

theorem probeKernel_box (u : ℝ) :
    (∫ t in (0 : ℝ)..β, cos (β - t) * kernel u t) = probeKernel β u := by
  have hs : Continuous (fun t : ℝ ↦ sin (β - t)) := by fun_prop
  have hc : Continuous (fun t : ℝ ↦ -cos (β - t)) := by fun_prop
  have hk : Continuous (kernel u) := continuous_iff_continuousAt.mpr
    fun t ↦ (hasDerivAt_kernel u t).continuousAt
  have hd : Continuous (fun t : ℝ ↦ cos (t * u) / π) := by fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := β) (u := fun t ↦ sin (β - t)) (v := kernel u)
    (u' := fun t ↦ -cos (β - t)) (v' := fun t ↦ cos (t * u) / π)
    hs.continuousOn hk.continuousOn
    (fun t _ ↦ by
      simpa only [Function.comp_def, Pi.sub_apply, id, zero_sub, mul_neg, mul_one] using
        (hasDerivAt_sin (β - t)).comp t
          ((hasDerivAt_const t β).sub (hasDerivAt_id t)))
    (fun t _ ↦ hasDerivAt_kernel u t)
    (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _)
  simpa only [sub_self, sin_zero, kernel, zero_div, zero_mul, mul_zero, sub_zero, neg_mul,
    intervalIntegral.integral_neg, zero_sub, neg_neg, ← mul_div_assoc,
    intervalIntegral.integral_div, probeKernel] using hparts.symm

theorem probeKernel_eq {u : ℝ} (hout : 1 < |u|) :
    probeKernel β u = (cos (β * u) - cos β) / (π * (1 - u ^ 2)) := by
  have hsq : 1 < u ^ 2 := (one_lt_sq_iff_one_lt_abs u).2 hout
  have hd (t : ℝ) : HasDerivAt
      (fun x ↦ cos (β - x) * cos (x * u) - u * (sin (β - x) * sin (x * u)))
      ((1 - u ^ 2) * (sin (β - t) * cos (t * u))) t := by
    have hl : HasDerivAt (fun x ↦ β - x) (-1) t := by
      change HasDerivAt ((fun _ : ℝ ↦ β) - id) (-1) t
      simpa only [zero_sub] using (hasDerivAt_const t β).sub (hasDerivAt_id t)
    have hr : HasDerivAt (fun x ↦ x * u) u t := by
      simpa only [id, one_mul] using (hasDerivAt_id t).mul_const u
    convert (((hasDerivAt_cos (β - t)).comp t hl).mul
      ((hasDerivAt_cos (t * u)).comp t hr)).sub
      ((((hasDerivAt_sin (β - t)).comp t hl).mul
        ((hasDerivAt_sin (t * u)).comp t hr)).const_mul u) using 1
    · rfl
    · simp only [Function.comp_apply]
      ring
  have hc : Continuous (fun t : ℝ ↦ (1 - u ^ 2) * (sin (β - t) * cos (t * u))) := by
    fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := β) (fun t _ ↦ hd t) (hc.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_const_mul, sub_self, cos_zero, one_mul, sin_zero, zero_mul,
    mul_zero, sub_zero, mul_one] at hi
  unfold probeKernel
  rw [eq_div_iff (mul_ne_zero pi_ne_zero (sub_ne_zero.mpr hsq.ne)), ← mul_assoc,
    div_mul_cancel₀ _ pi_ne_zero, mul_comm]
  exact hi

theorem probeKernel_abs_le (hβ : 0 < β) (hu : β < π) (u : ℝ) :
    |probeKernel β u| ≤ 1 := by
  have hi : |∫ t in (0 : ℝ)..β, sin (β - t) * cos (t * u)| ≤ β := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hβ, one_mul] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := β) (C := 1)
        (f := fun t ↦ sin (β - t) * cos (t * u)) fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa only [one_mul] using mul_le_mul (abs_sin_le_one (β - t))
          (abs_cos_le_one (t * u)) (abs_nonneg _) zero_le_one)
  rw [probeKernel, abs_div, abs_of_pos pi_pos]
  exact (div_le_iff₀ pi_pos).2 (by simpa only [one_mul] using hi.trans hu.le)

theorem probeKernel_tail (hβ : 0 < β) (hu : β < π) {u : ℝ} (hx : 2 ≤ |u|) :
    |probeKernel β u| ≤ 2 / |u| ^ 2 := by
  have hout : 1 < |u| := by linarith
  have hsq : 4 ≤ u ^ 2 := calc
    _ = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ |u| ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    _ = _ := sq_abs u
  have hden : u ^ 2 ≤ π * (u ^ 2 - 1) := calc
    _ ≤ 2 * (u ^ 2 - 1) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [pi_gt_three]) (by linarith)
  rw [probeKernel_eq hout, abs_div, abs_mul, abs_of_pos pi_pos,
    abs_of_nonpos (show 1 - u ^ 2 ≤ 0 by linarith), neg_sub, sq_abs]
  have hcosβ : -1 ≤ cos β := by
    simpa only [cos_pi] using cos_le_cos_of_nonneg_of_le_pi hβ.le (le_refl π) hu.le
  have hc : |cos (β * u) - cos β| ≤ 2 := abs_le.mpr
    ⟨by linarith [neg_one_le_cos (β * u), cos_le_one β],
      by linarith [cos_le_one (β * u)]⟩
  exact (div_le_div_of_nonneg_right hc ((sq_nonneg u).trans hden)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) hden)

theorem probeKernel_lipschitz (hβ : 0 < β) (hu : β < π) (u v : ℝ) :
    |probeKernel β u - probeKernel β v| ≤ 4 * |u - v| := by
  have hc (w : ℝ) : Continuous (fun t : ℝ ↦ sin (β - t) * cos (t * w)) := by fun_prop
  unfold probeKernel
  rw [← sub_div, ← intervalIntegral.integral_sub ((hc u).intervalIntegrable _ _)
    ((hc v).intervalIntegrable _ _), abs_div, abs_of_pos pi_pos]
  apply (div_le_iff₀ pi_pos).2
  have hi :
      |∫ t in (0 : ℝ)..β, sin (β - t) * cos (t * u) - sin (β - t) * cos (t * v)| ≤
        (β * |u - v|) * β := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hβ] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := β)
        (C := β * |u - v|) (f := fun t ↦ sin (β - t) * cos (t * u) -
          sin (β - t) * cos (t * v)) fun t ht ↦ by
        rw [uIoc_of_le hβ.le] at ht
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        calc
          _ ≤ |cos (t * u) - cos (t * v)| := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right
              (abs_sin_le_one (β - t)) (abs_nonneg (cos (t * u) - cos (t * v)))
          _ ≤ |t * u - t * v| := abs_cos_sub_cos_le _ _
          _ = t * |u - v| := by rw [← mul_sub, abs_mul, abs_of_nonneg ht.1.le]
          _ ≤ β * |u - v| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
  refine hi.trans ?_
  have hδ : 0 ≤ |u - v| := abs_nonneg _
  calc
    _ ≤ (π * |u - v|) * π :=
      mul_le_mul (mul_le_mul_of_nonneg_right hu.le hδ) hu.le hβ.le (by positivity)
    _ ≤ (4 * |u - v|) * π :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pi_lt_four.le hδ) pi_pos.le

theorem two_lt_probePeriod (hβ : 0 < β) (hu : β < π) : 2 < probePeriod β := by
  exact (lt_div_iff₀ hβ).2 (by linarith)

private theorem mul_probePeriod (hβ : 0 < β) : β * probePeriod β = 2 * π := by
  rw [probePeriod, mul_comm β, div_mul_cancel₀ _ hβ.ne']

private theorem cos_probe_shift (hβ : 0 < β) (u : ℝ) (k : ℤ) :
    cos (β * (u + k * probePeriod β)) = cos (β * u) := by
  rw [mul_add, show β * (k * probePeriod β) = k * (β * probePeriod β) by ring,
    mul_probePeriod hβ, cos_add_int_mul_two_pi]

private theorem probeKernel_one_nonneg (hβ : 0 < β) (hu : β < π) :
    0 ≤ probeKernel β 1 := by
  have hd (t : ℝ) : HasDerivAt (fun x ↦ (x * sin β + cos (β - 2 * x) / 2) / 2)
      (sin (β - t) * cos t) t := by
    have hinner : HasDerivAt (fun x ↦ β - 2 * x) (-2) t := by
      simpa only [id, mul_one] using ((hasDerivAt_id t).const_mul 2).const_sub β
    convert (((hasDerivAt_id t).mul_const (sin β)).add
      (((hasDerivAt_cos (β - 2 * t)).comp t hinner).div_const 2)).div_const 2 using 1
    · rfl
    · simp only [one_mul]
      have ht := two_mul_sin_mul_cos (β - t) t
      rw [show β - t - t = β - 2 * t by ring, sub_add_cancel] at ht
      linarith only [ht]
  have hc : Continuous (fun t : ℝ ↦ sin (β - t) * cos t) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := β) (fun t _ ↦ hd t) (hc.intervalIntegrable _ _)
  simp only [probeKernel, mul_one, hi, mul_zero, zero_mul, zero_add, sub_zero,
    show β - 2 * β = -β by ring, cos_neg]
  rw [show (β * sin β + cos β / 2) / 2 - cos β / 2 / 2 = β * sin β / 2 by ring]
  exact div_nonneg (div_nonneg (mul_nonneg hβ.le (sin_nonneg_of_nonneg_of_le_pi hβ.le hu.le))
    (by norm_num)) pi_pos.le

private theorem probeKernel_neg (β u : ℝ) : probeKernel β (-u) = probeKernel β u := by
  simp only [probeKernel, mul_neg, cos_neg]

theorem probeKernel_strip (hβ : 0 < β) (hu : β < π) {u : ℝ}
    (hx : u ∈ Set.Icc 1 (probePeriod β - 1)) (k : ℤ) :
    0 ≤ probeKernel β (u + k * probePeriod β) := by
  have hP : 0 < probePeriod β := div_pos (by positivity) hβ
  have hshift : 1 ≤ |u + k * probePeriod β| := by
    rcases le_or_gt 0 k with hk | hk
    · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      exact (hx.1.trans (le_add_of_nonneg_right (mul_nonneg hk' hP.le))).trans (le_abs_self _)
    · have hk₁ : k ≤ -1 := by omega
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk₁
      have hm := mul_le_mul_of_nonneg_right hk' hP.le
      exact (show 1 ≤ -(u + k * probePeriod β) by linarith only [hm, hx.2]).trans
        (neg_le_abs _)
  rcases lt_or_eq_of_le hshift with hout | heq
  · have hlo : β ≤ β * u := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.1 hβ.le
    have hhi : β * u ≤ 2 * π - β := by
      simpa only [mul_sub, mul_one, mul_probePeriod hβ] using
        mul_le_mul_of_nonneg_left hx.2 hβ.le
    have hc : cos (β * u) ≤ cos β := by
      rcases le_or_gt (β * u) π with ha | ha
      · exact cos_le_cos_of_nonneg_of_le_pi hβ.le ha hlo
      · rw [← cos_two_pi_sub (β * u)]
        exact cos_le_cos_of_nonneg_of_le_pi hβ.le (by linarith) (by linarith)
    rw [probeKernel_eq hout, cos_probe_shift hβ]
    have hsq := (one_lt_sq_iff_one_lt_abs _).2 hout
    have hden : π * (1 - (u + k * probePeriod β) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg pi_pos (sub_neg.mpr hsq)
    exact div_nonneg_iff.mpr (Or.inr ⟨sub_nonpos.mpr hc, hden.le⟩)
  · rcases abs_cases (u + k * probePeriod β) with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [← ha, ← heq]
      exact probeKernel_one_nonneg hβ hu
    · have hb : u + k * probePeriod β = -1 := by linarith only [ha, heq]
      rw [hb, probeKernel_neg]
      exact probeKernel_one_nonneg hβ hu

theorem probeKernel_cover (hβ : 0 < β) (hu : β < π) {u : ℝ} (hout : 1 < |u|)
    (hp : 0 < probeKernel β u) :
    ∃ k : ℤ, u - k * probePeriod β ∈ Set.Icc 1 (probePeriod β - 1) := by
  let P := probePeriod β
  let k : ℤ := ⌊u / P⌋
  let r := u - (k : ℝ) * P
  have hP : 0 < P := div_pos (by positivity) hβ
  have hPβ : β * P = 2 * π := mul_probePeriod hβ
  have hr₀ : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hP).mp (Int.floor_le (u / P)))
  have hrP : r < P := by
    have hk := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (u / P))
    change u < ((k : ℝ) + 1) * P at hk
    dsimp only [r]
    rw [add_mul, one_mul] at hk
    linarith
  have hcos : cos (β * r) < cos β := by
    have hsq : 1 < u ^ 2 := (one_lt_sq_iff_one_lt_abs u).2 hout
    have hden : π * (1 - u ^ 2) < 0 := mul_neg_of_pos_of_neg pi_pos (sub_neg.mpr hsq)
    rw [probeKernel_eq hout] at hp
    have hc := (div_pos_iff.mp hp).resolve_left (fun h ↦ hden.not_gt h.2)
    have hshift : u = r + k * probePeriod β := by
      change u = (u - (k : ℝ) * P) + k * P
      ring
    have hperiod := cos_probe_shift hβ r k
    rw [← hshift] at hperiod
    rw [← hperiod]
    exact sub_neg.mp hc.1
  refine ⟨k, ?_, ?_⟩
  · change 1 ≤ r
    by_contra! hr
    have ha : β * r ≤ β := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.le hβ.le
    exact hcos.not_ge (cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hβ.le hr₀) hu.le ha)
  · change r ≤ P - 1
    by_contra! hr
    have ha : 2 * π - β * r ≤ β := by
      have hm := mul_le_mul_of_nonneg_left hr.le hβ.le
      rw [mul_sub, mul_one, hPβ] at hm
      linarith
    have hb : 0 ≤ 2 * π - β * r := by
      rw [← hPβ, ← mul_sub]
      exact mul_nonneg hβ.le (sub_nonneg.mpr hrP.le)
    exact hcos.not_ge (by
      rw [← cos_two_pi_sub (β * r)]
      exact cos_le_cos_of_nonneg_of_le_pi hb hu.le ha)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_box' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_box

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_eq

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_strip' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_strip

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_cover' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_cover
