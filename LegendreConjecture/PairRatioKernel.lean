module

public import LegendreConjecture.PairDerivative
public import LegendreConjecture.PairHeights

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized Gaussian triangle and its bound on the shifted contour. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Filter MeasureTheory Set
open scoped Topology

/-- The Gaussian-triangle normalization, before inserting the phase. -/
@[expose] noncomputable def pairGaussianValue (M : ℝ) : ℝ :=
  ∫ t in -M..M, (1 - |t| / M) * Real.exp (-t ^ 2)

/-- The Gaussian-smoothed triangular window of (5.8), normalized at zero. -/
@[expose] noncomputable def pairGaussianTriangle (M : ℝ) (z : ℂ) : ℂ :=
  (∫ t : ℝ in -M..M, ((1 - |t| / M : ℝ) : ℂ) * Complex.exp (-(z - t) ^ 2)) /
    (pairGaussianValue M : ℂ)

/-- The Gaussian triangle times the phase, evaluated at (r-2i/\log H). -/
@[expose] noncomputable def pairRatioWeight (n : ℕ) (H r : ℝ) : ℂ :=
  let w : ℂ := r - (2 * pairSigma H : ℝ) * I
  pairGaussianTriangle (pairWidth H) w * Complex.cos (w * Real.log (squareCenter n))

private theorem triangle_nonneg {M t : ℝ} (hM : 0 < M) (ht : t ∈ Icc (-M) M) :
    0 ≤ 1 - |t| / M :=
  sub_nonneg.mpr ((div_le_one hM).mpr (abs_le.mpr ht))

theorem pairGaussianValue_pos {M : ℝ} (hM : 0 < M) : 0 < pairGaussianValue M := by
  apply intervalIntegral.integral_pos (by linarith) (by fun_prop)
  · exact fun _ ht ↦ mul_nonneg (triangle_nonneg hM ⟨ht.1.le, ht.2⟩) (Real.exp_pos _).le
  · exact ⟨0, ⟨by linarith, hM.le⟩, by simp⟩

theorem pairGaussianTriangle_zero {M : ℝ} (hM : 0 < M) :
    pairGaussianTriangle M 0 = 1 := by
  unfold pairGaussianTriangle pairGaussianValue
  simp only [zero_sub, neg_sq, ← ofReal_pow, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul,
    intervalIntegral.integral_ofReal]
  exact div_self (ofReal_ne_zero.mpr (pairGaussianValue_pos hM).ne')

theorem continuous_pairGaussianTriangle {M : ℝ} (hM : 0 ≤ M) :
    Continuous (pairGaussianTriangle M) := by
  unfold pairGaussianTriangle
  simp only [intervalIntegral.integral_of_le (show -M ≤ M by linarith),
    ← integral_Icc_eq_integral_Ioc]
  exact (continuous_parametric_integral_of_continuous
    (f := fun z : ℂ ↦ fun t : ℝ ↦ ((1 - |t| / M : ℝ) : ℂ) * Complex.exp (-(z - t) ^ 2))
    (by fun_prop) isCompact_Icc).div_const _

theorem continuous_pairRatioWeight (n : ℕ) {H : ℝ} (hM : 0 ≤ pairWidth H) :
    Continuous (pairRatioWeight n H) := by
  unfold pairRatioWeight
  exact ((continuous_pairGaussianTriangle hM).comp (by fun_prop)).mul (by fun_prop)

private theorem pairGaussianValue_eq_integral {M : ℝ} (hM : 0 < M) :
    pairGaussianValue M = ∫ t : ℝ, max (1 - |t| / M) 0 * Real.exp (-t ^ 2) := by
  rw [pairGaussianValue, intervalIntegral.integral_of_le (show -M ≤ M by linarith),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  congr 1
  funext t
  by_cases ht : t ∈ Icc (-M) M
  · rw [indicator_of_mem ht, max_eq_left (triangle_nonneg hM ht)]
  · have ht' : M < |t| := lt_of_not_ge (fun h ↦ ht (abs_le.mp h))
    rw [indicator_of_notMem ht, max_eq_right (sub_nonpos.mpr
      ((le_div_iff₀ hM).mpr (by simpa using ht'.le))), zero_mul]

private theorem tendsto_pairGaussianValue :
    Tendsto pairGaussianValue atTop (𝓝 (Real.sqrt Real.pi)) := by
  rw [← div_one Real.pi, ← integral_gaussian 1]
  have hg := integrable_exp_neg_mul_sq (show 0 < (1 : ℝ) by norm_num)
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun M t : ℝ ↦ max (1 - |t| / M) 0 * Real.exp (-t ^ 2))
    (fun t : ℝ ↦ Real.exp (-t ^ 2)) ?_ ?_ (by simpa using hg) ?_).congr' ?_
  · exact Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    exact ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hM)) zero_le_one)
  · exact ae_of_all _ fun t ↦ by
      have h := (tendsto_const_nhds (x := |t|)).mul tendsto_inv_atTop_zero
      simpa only [← div_eq_mul_inv, mul_zero, sub_zero, max_eq_left zero_le_one,
        one_mul, neg_mul, one_mul] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h).max
          (tendsto_const_nhds (x := (0 : ℝ)))).mul (tendsto_const_nhds (x := Real.exp (-t ^ 2)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM using
      (pairGaussianValue_eq_integral hM).symm

private theorem norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h := norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I))
  rw [← Complex.two_cos, norm_mul, norm_ofNat, Complex.norm_exp_mul_I,
    Complex.norm_exp_mul_I, neg_im, neg_neg] at h
  linarith only [h, Real.exp_le_exp.mpr (le_abs_self z.im),
    Real.exp_le_exp.mpr (neg_le_abs z.im)]

theorem norm_pairGaussianTriangle_le {M : ℝ} (hM : 0 < M) (r b : ℝ) :
    ‖pairGaussianTriangle M ((r : ℂ) + b * I)‖ ≤
      Real.exp (b ^ 2) * (Real.sqrt Real.pi / pairGaussianValue M) := by
  have hM' : -M ≤ M := by linarith
  have hpoint (t : ℝ) (ht : t ∈ Icc (-M) M) :
      ‖((1 - |t| / M : ℝ) : ℂ) * Complex.exp (-((r : ℂ) + b * I - t) ^ 2)‖ ≤
        Real.exp (b ^ 2) * Real.exp (-(t - r) ^ 2) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (triangle_nonneg hM ht),
      Complex.norm_exp, ← Real.exp_add]
    have heq : (-((r : ℂ) + b * I - t) ^ 2).re = b ^ 2 + -(t - r) ^ 2 := by
      simp [pow_two, Complex.mul_re, Complex.mul_im]
      ring
    rw [heq]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (sub_le_self _ (div_nonneg (abs_nonneg _) hM.le))
  have hshift : (∫ t in -M..M, Real.exp (-(t - r) ^ 2)) ≤ Real.sqrt Real.pi := by
    rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ Real.exp (-t ^ 2)) r,
      intervalIntegral.integral_of_le (sub_le_sub_right hM' _)]
    have hi : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) :=
      by simpa using integrable_exp_neg_mul_sq (show 0 < (1 : ℝ) by norm_num)
    have hb := setIntegral_le_integral hi (ae_of_all volume fun t ↦ (Real.exp_pos _).le)
      (s := Ioc (-M - r) (M - r))
    have hg : (∫ t : ℝ, Real.exp (-t ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    exact hb.trans_eq hg
  unfold pairGaussianTriangle
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (pairGaussianValue_pos hM),
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pairGaussianValue_pos hM).le
  refine (intervalIntegral.norm_integral_le_integral_norm hM').trans ?_
  calc
    _ ≤ ∫ t in -M..M, Real.exp (b ^ 2) * Real.exp (-(t - r) ^ 2) :=
      intervalIntegral.integral_mono_on hM'
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) hpoint
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hshift (Real.exp_pos _).le

private theorem tendsto_height : Tendsto height atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  simp [height]

private theorem eventually_log_squareCenter_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℝ, height n / (Real.log (height n)) ^ 2 ≤ H →
      |Real.log (squareCenter n)| ≤ (2 + δ) * Real.log H := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_height
  have hsmall := (Real.isLittleO_log_id_atTop.bound
    (show 0 < δ / (2 * (2 + δ)) by positivity))
  filter_upwards [hlog.eventually hsmall, hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with n hsmall hlog hn H hH
  have hT : 0 < height n := by unfold height; positivity
  change 1 ≤ Real.log (height n) at hlog
  have hL : 0 < Real.log (height n) := zero_lt_one.trans_le hlog
  have hV : 1 ≤ squareCenter n := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold squareCenter
    nlinarith
  have hVT : squareCenter n ≤ height n ^ 2 := by
    unfold squareCenter height
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_of_nonneg (Real.log_nonneg hV)]
  have h₁ := Real.log_le_log (zero_lt_one.trans_le hV) hVT
  rw [Real.log_pow] at h₁
  norm_num at h₁
  have hlow : 0 < height n / (Real.log (height n)) ^ 2 := by positivity
  have h₂ := Real.log_le_log hlow hH
  rw [Real.log_div hT.ne' (by positivity), Real.log_pow] at h₂
  norm_num at h₂
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_pos hL,
    abs_of_nonneg (Real.log_nonneg hlog)] at hsmall
  have h₄ := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2 * (2 + δ) by positivity)
  rw [← mul_assoc, show 2 * (2 + δ) * (δ / (2 * (2 + δ))) = δ by
    field_simp [show 2 + δ ≠ 0 by positivity]] at h₄
  nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 + δ by positivity), h₄]

private theorem eventually_height_floor (P : ℝ → Prop) (h : ∀ᶠ H in atTop, P H) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℝ, height n / (Real.log (height n)) ^ 2 ≤ H → P H := by
  rcases eventually_atTop.mp h with ⟨A, hA⟩
  have hs : Tendsto (fun n : ℕ ↦ n + 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n 2) tendsto_id
  have hlog := Real.tendsto_log_atTop.comp tendsto_height
  have hpos : 0 < max A 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [hs.eventually (eventually_log_power_le 2 hpos),
    hlog.eventually_ge_atTop 1] with n hn hl H hH
  change 1 ≤ Real.log (height n) at hl
  have hd : 0 < (Real.log (height n)) ^ 2 := pow_pos (zero_lt_one.trans_le hl) 2
  have hn' : max A 1 * (Real.log (height n)) ^ 2 ≤ height n := by
    simpa [height] using hn
  exact hA H ((le_max_left _ _).trans (((le_div_iff₀ hd).mpr hn').trans hH))

/-- Eventually the same bound holds on every retained block and at every real ordinate. -/
theorem eventually_norm_pairRatioWeight_le :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℝ, height n / (Real.log (height n)) ^ 2 ≤ H →
      0 < pairWidth H ∧ pairSigma H < 1 / 2 ∧ ∀ r : ℝ, ‖pairRatioWeight n H r‖ ≤ 58 := by
  have hexp : Real.exp 4 < 58 := by
    have he : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by simp [← Real.exp_nat_mul]
    rw [he]
    calc
      _ ≤ (2.7182818286 : ℝ) ^ 4 := by gcongr; exact Real.exp_one_lt_d9.le
      _ < _ := by norm_num
  have hc : Continuous (fun δ : ℝ ↦ (1 + δ) * Real.exp (δ ^ 2 + 4 + 2 * δ)) := by fun_prop
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      (1 + δ) * Real.exp (δ ^ 2 + 4 + 2 * δ) < 58 :=
    (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hexp))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδbound, hδpos⟩ := (hδ.and self_mem_nhdsWithin).exists
  change 0 < δ at hδpos
  have hs : Tendsto pairSigma atTop (𝓝 0) := by
    exact Real.tendsto_log_atTop.inv_tendsto_atTop.congr fun H ↦ (one_div _).symm
  have hw : Tendsto pairWidth atTop atTop := by
    exact Tendsto.const_mul_atTop (by positivity : 0 < 8 * Real.pi) Real.tendsto_log_atTop
  have hd : Tendsto (fun H ↦ Real.sqrt Real.pi / pairGaussianValue (pairWidth H)) atTop (𝓝 1) := by
    have hp := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h := (tendsto_const_nhds (x := Real.sqrt Real.pi)).div
      (tendsto_pairGaussianValue.comp hw) hp
    rw [div_self hp] at h
    exact h.congr fun _ ↦ rfl
  have hH := eventually_height_floor _
    ((hw.eventually_gt_atTop 0).and ((hs.eventually (gt_mem_nhds
      (show 0 < min (1 / 2) (δ / 2) by positivity))).and
      (hd.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith)))))
  filter_upwards [hH, eventually_log_squareCenter_le hδpos] with n hn hn' H hH
  obtain ⟨hM, hσ, hd⟩ := hn H hH
  have hlog : 0 < Real.log H := by
    by_contra! hh
    exact hM.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh)
  have hσpos : 0 < pairSigma H := one_div_pos.mpr hlog
  have hσδ : 2 * pairSigma H ≤ δ := by linarith [(lt_min_iff.mp hσ).2]
  have hlogb := hn' H hH
  refine ⟨hM, (lt_min_iff.mp hσ).1, fun r ↦ ?_⟩
  let w : ℂ := r - (2 * pairSigma H : ℝ) * I
  have hwim : (w * (Real.log (squareCenter n) : ℂ)).im =
      -(2 * pairSigma H) * Real.log (squareCenter n) := by
    simp [w, Complex.mul_im]
  have hcos : ‖Complex.cos (w * (Real.log (squareCenter n) : ℂ))‖ ≤
      Real.exp (4 + 2 * δ) := by
    refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    rw [hwim, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * pairSigma H)]
    calc
      _ ≤ (2 * pairSigma H) * ((2 + δ) * Real.log H) :=
        mul_le_mul_of_nonneg_left hlogb (by positivity)
      _ = _ := by unfold pairSigma; field_simp; ring
  have hφ : ‖pairGaussianTriangle (pairWidth H) w‖ ≤ Real.exp (δ ^ 2) * (1 + δ) := by
    have h := norm_pairGaussianTriangle_le hM r (-(2 * pairSigma H))
    rw [ofReal_neg, neg_mul, ← sub_eq_add_neg, neg_sq] at h
    refine h.trans (mul_le_mul ?_ hd.le
      (div_nonneg (Real.sqrt_nonneg _) (pairGaussianValue_pos hM).le) (Real.exp_pos _).le)
    exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) hσδ 2)
  change ‖pairGaussianTriangle (pairWidth H) w * _‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ (Real.exp (δ ^ 2) * (1 + δ)) * Real.exp (4 + 2 * δ) :=
      mul_le_mul hφ hcos (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (by positivity))
    _ = (1 + δ) * (Real.exp (δ ^ 2) * Real.exp (4 + 2 * δ)) := by ring
    _ = (1 + δ) * Real.exp (δ ^ 2 + 4 + 2 * δ) := by
      rw [← Real.exp_add]
      exact congrArg (fun x ↦ (1 + δ) * Real.exp x) (by ring)
    _ ≤ _ := hδbound.le

end LegendreConjecture.OneSidedZeros
