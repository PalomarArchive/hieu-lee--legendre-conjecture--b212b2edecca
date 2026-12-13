module

public import LegendreConjecture.OneSidedZeros
public import LegendreConjecture.SmoothedIndicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sine-kernel formula for a box integral of a cosine density. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real MeasureTheory Set

/-- The cosine density associated to `f` on the frequency interval `[-1, 1]`. -/
@[expose] noncomputable def cosineDensity (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, f v * Real.cos (s * v) / (2 * Real.pi)

private theorem integral_cos_box (γ V : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (∫ s in (γ - V)..(γ + V), cos (s * v)) = 2 * cos (γ * v) * sin (V * v) / v := by
  rw [intervalIntegral.integral_comp_mul_right cos hv, integral_cos, smul_eq_mul, sin_sub_sin,
    show ((γ + V) * v - (γ - V) * v) / 2 = V * v by ring,
    show ((γ + V) * v + (γ - V) * v) / 2 = γ * v by ring]
  simp only [div_eq_mul_inv]
  ring

/-- Integrating the cosine density over the cutoff box gives the scaled sine kernel. -/
theorem softIndicator_cosineDensity {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (γ : ℝ) :
    softIndicator (cosineDensity f) (t * height n) γ =
      height n * ∫ v in (-1 : ℝ)..1, f v * kernel (height n * v) t * Real.cos (γ * v) := by
  let V := t * height n
  have hheight : 0 < height n := by unfold height; positivity
  have hV : 0 ≤ V := mul_nonneg ht hheight.le
  have hbox : γ - V ≤ γ + V := (sub_le_self γ hV).trans (le_add_of_nonneg_right hV)
  have hband : (-1 : ℝ) ≤ 1 := by norm_num
  have hcont : Continuous (fun p : ℝ × ℝ ↦ f p.2 * cos (p.1 * p.2) / (2 * π)) := by
    fun_prop
  have hint : Integrable (fun p : ℝ × ℝ ↦ f p.2 * cos (p.1 * p.2) / (2 * π))
      ((volume.restrict (Ioc (γ - V) (γ + V))).prod (volume.restrict (Ioc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  calc
    softIndicator (cosineDensity f) (t * height n) γ =
        ∫ s in (γ - V)..(γ + V), ∫ v in (-1 : ℝ)..1, f v * cos (s * v) / (2 * π) := by
      rw [softIndicator, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbox]
      rfl
    _ = ∫ v in (-1 : ℝ)..1, ∫ s in (γ - V)..(γ + V), f v * cos (s * v) / (2 * π) := by
      simpa only [intervalIntegral.integral_of_le hbox, intervalIntegral.integral_of_le hband] using
        integral_integral_swap (f := fun s v : ℝ ↦ f v * cos (s * v) / (2 * π)) hint
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
      by_cases hv : v = 0
      · subst v
        simp [kernel, intervalIntegral.integral_const, V]
        ring
      · rw [integral_cos_box γ V hv, kernel_eq_sin_div (mul_ne_zero hheight.ne' hv)]
        dsimp [V]
        rw [mul_assoc t (height n) v]
        field_simp [pi_ne_zero, hv, hheight.ne']

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.softIndicator_cosineDensity' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.softIndicator_cosineDensity
