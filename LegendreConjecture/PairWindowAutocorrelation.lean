module

public import LegendreConjecture.PairWindow
import Mathlib.Analysis.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Autocorrelation of the Gaussian-smoothed uniform window. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Real Set
open scoped Convolution

local notation "pairGaussian" => (fun x : ℝ ↦ √(2 / π) * exp (-2 * x ^ 2))

private def uniformWindow (M : ℝ) : ℝ → ℝ :=
  (Icc (-(M / 2)) (M / 2)).indicator (fun _ ↦ 1 / M)

private theorem integrable_uniformWindow (M : ℝ) : Integrable (uniformWindow M) := by
  rw [uniformWindow, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const measure_Icc_lt_top.ne

private theorem norm_uniformWindow_le (M x : ℝ) : ‖uniformWindow M x‖ ≤ |1 / M| := by
  by_cases hx : x ∈ Icc (-(M / 2)) (M / 2)
  · simp [uniformWindow, hx, Real.norm_eq_abs]
  · simp [uniformWindow, hx]

private theorem integrable_pairGaussian : Integrable pairGaussian :=
  (integrable_exp_neg_mul_sq two_pos).const_mul _

private theorem norm_pairGaussian_le (x : ℝ) : ‖pairGaussian x‖ ≤ √(2 / π) := by
  rw [Real.norm_of_nonneg (by positivity)]
  have hx : exp (-2 * x ^ 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  simpa using mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (2 / π))

private theorem scalar_convolution_eq (f g : ℝ → ℝ) (x : ℝ) :
    (f ⋆ g) x = ∫ t, f t * g (x - t) := rfl

private theorem scalar_convolution_comm (f g : ℝ → ℝ) : f ⋆ g = g ⋆ f := by
  apply convolution_symm
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  exact mul_comm b a

private theorem scalar_convolution_assoc {f g k : ℝ → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hk : Integrable k) {C : ℝ} (hb : ∀ x, ‖k x‖ ≤ C) :
    (f ⋆ g) ⋆ k = f ⋆ g ⋆ k := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  ext x
  apply convolution_assoc' L L L L (fun a b c ↦ mul_assoc a b c)
    (hf.ae_convolution_exists L hg) (hg.ae_convolution_exists L hk)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ k (x - p.1)) (volume.prod volume) :=
    (hk.comp_sub_left x).aestronglyMeasurable.comp_fst
  change Integrable (fun p : ℝ × ℝ ↦ f p.2 * (g (p.1 - p.2) * k (x - p.1)))
    (volume.prod volume)
  simpa only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← mul_assoc] using
    (hf.convolution_integrand L hg).mul_bdd hmeas
      (Eventually.of_forall fun (p : ℝ × ℝ) ↦ hb (x - p.1))

private theorem pairWindow_eq_convolution {M : ℝ} (hM : 1 ≤ M) :
    pairWindow M = uniformWindow M ⋆ pairGaussian := by
  ext x
  rw [scalar_convolution_eq, pairWindow, intervalIntegral.integral_of_le (by linarith)]
  simp_rw [uniformWindow, ← Set.indicator_mul_left _ (fun _ : ℝ ↦ 1 / M)
    (fun t ↦ pairGaussian (x - t))]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  conv_rhs => rw [integral_const_mul]
  ring

private theorem pairWindow_even {M : ℝ} (hM : 1 ≤ M) (x : ℝ) :
    pairWindow M (-x) = pairWindow M x := by
  rw [pairWindow_eq_convolution hM]
  apply convolution_neg_of_neg_eq
  · refine Eventually.of_forall fun t ↦ ?_
    have ht : -t ∈ Icc (-(M / 2)) (M / 2) ↔ t ∈ Icc (-(M / 2)) (M / 2) := by
      simp only [mem_Icc]
      constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [uniformWindow, Set.indicator, ht]
  · exact Eventually.of_forall fun t ↦ by simp

private theorem uniformWindow_convolution (M x : ℝ) :
    (uniformWindow M ⋆ uniformWindow M) x = max (M - |x|) 0 / M ^ 2 := by
  rw [scalar_convolution_eq]
  have hpre : ∀ t : ℝ, x - t ∈ Icc (-(M / 2)) (M / 2) ↔
      t ∈ Icc (x - M / 2) (x + M / 2) := by
    intro t
    simp only [mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  simp_rw [uniformWindow, Set.indicator, hpre]
  rw [show (fun t : ℝ ↦ (if t ∈ Icc (-(M / 2)) (M / 2) then 1 / M else 0) *
      (if t ∈ Icc (x - M / 2) (x + M / 2) then 1 / M else 0)) =
      (Icc (-(M / 2)) (M / 2) ∩ Icc (x - M / 2) (x + M / 2)).indicator
        (fun _ ↦ (1 : ℝ) / M ^ 2) by
    funext t
    simp only [Set.indicator, mem_inter_iff]
    split_ifs <;> simp_all [pow_two]]
  rw [integral_indicator_const _ (measurableSet_Icc.inter measurableSet_Icc), Icc_inter_Icc,
    Real.volume_real_Icc, smul_eq_mul, ← div_eq_mul_one_div]
  congr 2
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, sup_eq_right.mpr (by linarith), inf_eq_left.mpr (by linarith)]
    ring
  · rw [abs_of_nonpos hx, sup_eq_left.mpr (by linarith), inf_eq_right.mpr (by linarith)]
    ring

private theorem pairGaussian_convolution (x : ℝ) :
    (pairGaussian ⋆ pairGaussian) x = exp (-x ^ 2) / √π := by
  rw [scalar_convolution_eq]
  simp_rw [show ∀ t : ℝ,
      pairGaussian t * pairGaussian (x - t) = (2 / π * exp (-x ^ 2)) *
        exp (-4 * (t - x / 2) ^ 2) from fun t ↦ by
    dsimp
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity), ← exp_add, mul_assoc, ← exp_add]
    congr 2
    ring]
  have hsqrt : √(4 : ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ ↦ exp (-4 * t ^ 2)),
    integral_gaussian, Real.sqrt_div pi_pos.le, hsqrt]
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  field_simp [pi_ne_zero, hπ]
  exact Real.sq_sqrt pi_pos.le

private theorem pairWindow_convolution {M : ℝ} (hM : 1 ≤ M) :
    pairWindow M ⋆ pairWindow M =
      (uniformWindow M ⋆ uniformWindow M) ⋆ (pairGaussian ⋆ pairGaussian) := by
  have hB := integrable_uniformWindow M
  have hG := integrable_pairGaussian
  rw [pairWindow_eq_convolution hM]
  calc
    _ = ((uniformWindow M ⋆ pairGaussian) ⋆ uniformWindow M) ⋆ pairGaussian :=
      (scalar_convolution_assoc (hB.integrable_convolution _ hG) hB hG norm_pairGaussian_le).symm
    _ = ((uniformWindow M ⋆ uniformWindow M) ⋆ pairGaussian) ⋆ pairGaussian := by
      rw [scalar_convolution_comm (uniformWindow M) pairGaussian,
        scalar_convolution_assoc hG hB hB (norm_uniformWindow_le M),
        scalar_convolution_comm pairGaussian (uniformWindow M ⋆ uniformWindow M)]
    _ = _ :=
      scalar_convolution_assoc (hB.integrable_convolution _ hB) hG hG norm_pairGaussian_le

theorem integrable_pairWindow_mul_sub {M : ℝ} (hM : 1 ≤ M) (a b : ℝ) :
    Integrable (fun x ↦ pairWindow M (x - a) * pairWindow M (x - b)) :=
  (integrable_pairWindow_sub hM a).mul_bdd (continuous_pairWindow_sub hM b).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (pairWindow_nonneg_sub hM b x)]
      exact pairWindow_le_sub hM b x)

/-- The autocorrelation is a triangular window of height one smoothed with the Gaussian
density of variance `1/2`, with an overall factor of `1/M`. -/
theorem integral_pairWindow_mul_sub {M : ℝ} (hM : 1 ≤ M) (a b : ℝ) :
    (∫ x, pairWindow M (x - a) * pairWindow M (x - b)) =
      (∫ t, max (1 - |t| / M) 0 * (exp (-((b - a) - t) ^ 2) / √π)) / M := by
  have hM0 : 0 < M := by linarith
  calc
    _ = (pairWindow M ⋆ pairWindow M) (b - a) := by
      rw [scalar_convolution_eq, ← integral_sub_right_eq_self
        (fun t ↦ pairWindow M t * pairWindow M ((b - a) - t)) a]
      apply integral_congr_ae
      refine Eventually.of_forall fun t ↦ ?_
      dsimp only
      rw [show b - a - (t - a) = -(t - b) by ring, pairWindow_even hM]
    _ = _ := by
      rw [pairWindow_convolution hM, scalar_convolution_eq, ← integral_div]
      simp_rw [uniformWindow_convolution, pairGaussian_convolution]
      apply integral_congr_ae
      refine Eventually.of_forall fun t ↦ ?_
      have h : max (1 - |t| / M) 0 = max (M - |t|) 0 / M := by
        rw [← max_div_div_right hM0.le, zero_div, sub_div, div_self hM0.ne']
      dsimp only
      rw [h]
      ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.integral_pairWindow_mul_sub' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_pairWindow_mul_sub
