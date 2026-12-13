module

public import LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform Lipschitz bound for the full sine kernel. -/

@[expose] public section

namespace LegendreConjecture.OneSidedZeros

open Real Set

private theorem kernel_eq_cos_integral (u t : ℝ) :
    kernel u t = ∫ x in (0 : ℝ)..t, cos (x * u) / π := by
  by_cases hu : u = 0
  · simp [hu, kernel, div_eq_mul_inv, intervalIntegral.integral_const, smul_eq_mul]
  · rw [kernel_eq_sin_div hu, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_mul_right cos hu, integral_cos]
    simp only [zero_mul, sin_zero, sub_zero, smul_eq_mul]
    field_simp

private theorem abs_kernel_sub_le (u v t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ 2 * π) :
    |kernel u t - kernel v t| ≤ 4 * π * |u - v| := by
  have hc (a : ℝ) : Continuous (fun x : ℝ ↦ cos (x * a) / π) :=
    (continuous_cos.comp (continuous_id.mul_const a)).div_const π
  rw [kernel_eq_cos_integral u t, kernel_eq_cos_integral v t,
    ← intervalIntegral.integral_sub ((hc u).intervalIntegrable _ _) ((hc v).intervalIntegrable _ _)]
  calc
    _ ≤ (2 * |u - v|) * t := by
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht₀] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := 0) (b := t) (C := 2 * |u - v|)
          (f := fun x ↦ cos (x * u) / π - cos (x * v) / π) fun x hx ↦ by
            rw [uIoc_of_le ht₀] at hx
            rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg pi_pos.le]
            apply (div_le_iff₀ pi_pos).2
            calc
              _ ≤ |x * u - x * v| := abs_cos_sub_cos_le _ _
              _ = x * |u - v| := by rw [← mul_sub, abs_mul, abs_of_nonneg hx.1.le]
              _ ≤ (2 * π) * |u - v| := mul_le_mul_of_nonneg_right (hx.2.trans ht) (abs_nonneg _)
              _ = _ := by ring)
    _ ≤ (2 * |u - v|) * (2 * π) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

theorem fullKernel_lipschitz (u v : ℝ) : |fullKernel u - fullKernel v| ≤ 100 * |u - v| := by
  have hw : Continuous weight := (continuous_const.sub continuous_cos).div_const _
  have hk (a : ℝ) : Continuous (kernel a) :=
    (continuous_id.div_const π).mul (continuous_sinc.comp (continuous_id.mul_const a))
  have hwk (a : ℝ) : Continuous (fun t ↦ weight t * kernel a t) := hw.mul (hk a)
  have hπ : 0 ≤ 2 * π := by positivity
  unfold fullKernel
  rw [← intervalIntegral.integral_sub ((hwk u).intervalIntegrable _ _)
    ((hwk v).intervalIntegrable _ _)]
  calc
    _ ≤ (4 * |u - v|) * (2 * π) := by
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hπ] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := 0) (b := 2 * π) (C := 4 * |u - v|)
          (f := fun t ↦ weight t * kernel u t - weight t * kernel v t) fun t ht ↦ by
            rw [uIoc_of_le hπ] at ht
            have hw₀ : 0 ≤ weight t := div_nonneg (sub_nonneg.mpr (cos_le_one t)) (by positivity)
            have hw₁ : weight t ≤ 1 / π := by
              unfold weight
              apply (div_le_iff₀ (by positivity : 0 < 2 * π)).2
              rw [show 1 / π * (2 * π) = 2 by field_simp]
              linarith [neg_one_le_cos t]
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw₀]
            calc
              _ ≤ (1 / π) * (4 * π * |u - v|) :=
                mul_le_mul hw₁ (abs_kernel_sub_le u v t ht.1.le ht.2) (abs_nonneg _) (by positivity)
              _ = _ := by field_simp)
    _ = (8 * π) * |u - v| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.fullKernel_lipschitz' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.fullKernel_lipschitz
