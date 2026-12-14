module

public import LegendreConjecture.ExactCosineCriterion
import all LegendreConjecture.ExactCosineCriterion
import all LegendreConjecture.CosineExplicit
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The integral representation and decay of the box-convolved cosine kernel. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

open Filter MeasureTheory OneSidedZeros PrimePowerFilter Real Set
open scoped FourierTransform Topology

/-- The base profile with one squared sinc multiplier for each proper prime power. -/
def verticalProfile (n : ℕ) (z : ℝ) : ℝ :=
  Q |z| * ∏ j ∈ properPrimePowers n, sinc (π * (windowRadius n * z / logRatio n j)) ^ 2

theorem verticalProfile_continuous (n : ℕ) : Continuous (verticalProfile n) := by
  unfold verticalProfile
  exact continuous_Q_abs.mul
    (continuous_finsetProd _ fun _ _ ↦ (continuous_sinc.comp (by fun_prop)).pow _)

theorem verticalProfile_even (n : ℕ) : (verticalProfile n).Even := by
  intro z
  simp only [verticalProfile, abs_neg, mul_neg, neg_div, sinc_neg]

private theorem baseVerticalKernel_eq_integral (t : ℝ) :
    baseVerticalKernel t = ∫ z in (0 : ℝ)..1, Q |z| * cos (t * z) := by
  have hc : Continuous (fun z : ℝ ↦ Q |z| * cos (t * z)) :=
    continuous_Q_abs.mul (by fun_prop)
  rw [baseVerticalKernel, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1)]
  congr 1
  · apply intervalIntegral.integral_congr
    intro z hz
    dsimp only
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hz
    rw [abs_of_nonneg hz.1, Q, ite_eq_right (not_lt.mpr hz.1), ite_eq_left hz.2]
  · apply intervalIntegral.integral_congr
    intro z hz
    dsimp only
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hz
    have hz0 := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hz.1
    rw [abs_of_nonneg hz0, Q, ite_eq_right (not_lt.mpr hz0), ite_eq_left hz.2]
    rcases hz.1.eq_or_lt with rfl | h
    · norm_num
    · rw [ite_eq_right h.not_ge]

private theorem integral_cos_box {A : ℝ} (hA : 0 < A) (t z : ℝ) :
    (∫ v in (t - A)..(t + A), cos (v * z)) = 2 * A * (sinc (A * z) * cos (t * z)) := by
  by_cases hz : z = 0
  · simp [hz]
    ring
  · rw [intervalIntegral.integral_comp_mul_right cos hz, integral_cos, smul_eq_mul,
      add_mul, sub_mul, sin_add, sin_sub, sinc_of_ne_zero (mul_ne_zero hA.ne' hz)]
    field_simp [hA.ne', hz]
    ring

private theorem uniformBoxAverage_cosineIntegral {w : ℝ → ℝ} (hw : Continuous w)
    {A : ℝ} (hA : 0 < A) (t : ℝ) :
    uniformBoxAverage A (fun s ↦ ∫ z in (0 : ℝ)..1, w z * cos (s * z)) t =
      ∫ z in (0 : ℝ)..1, (w z * sinc (A * z)) * cos (t * z) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ w p.2 * cos (p.1 * p.2)) := by fun_prop
  have hs : IntegrableOn (fun p : ℝ × ℝ ↦ w p.2 * cos (p.1 * p.2))
      (uIoc (t - A) (t + A) ×ˢ uIoc (0 : ℝ) 1) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [uniformBoxAverage,
    intervalIntegral_intervalIntegral_swap (F := fun v z ↦ w z * cos (v * z)) hs,
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [intervalIntegral.integral_const_mul, integral_cos_box hA, mul_left_comm (w z),
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hA.ne'), ← mul_assoc]

private theorem continuous_widthProduct (widths : List ℝ) :
    Continuous (fun z : ℝ ↦ (widths.map (fun A ↦ sinc (A * z))).prod) := by
  induction widths with
  | nil => exact continuous_const
  | cons A widths ih =>
    exact (continuous_sinc.comp (continuous_const.mul continuous_id)).mul ih

private theorem uniformBoxConvolutions_eq_integral (widths : List ℝ)
    (hwidths : ∀ A ∈ widths, 0 < A) (t : ℝ) :
    uniformBoxConvolutions widths baseVerticalKernel t =
      ∫ z in (0 : ℝ)..1, (Q |z| * (widths.map (fun A ↦ sinc (A * z))).prod) * cos (t * z) := by
  induction widths generalizing t with
  | nil =>
    simpa only [uniformBoxConvolutions, List.foldr_nil, List.map_nil, List.prod_nil, mul_one]
      using baseVerticalKernel_eq_integral t
  | cons A widths ih =>
    have heq := funext (ih (fun a ha ↦ hwidths a (List.mem_cons_of_mem A ha)))
    have hw : Continuous (fun z : ℝ ↦ Q |z| * (widths.map (fun A ↦ sinc (A * z))).prod) :=
      continuous_Q_abs.mul (continuous_widthProduct widths)
    change uniformBoxAverage A (uniformBoxConvolutions widths baseVerticalKernel) t = _
    rw [heq, uniformBoxAverage_cosineIntegral hw (hwidths A List.mem_cons_self)]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [List.map_cons, List.prod_cons]
    ring

private theorem sinc_boxWidth (n j : ℕ) (z : ℝ) :
    sinc ((π * windowRadius n / |logRatio n j|) * z) =
      sinc (π * (windowRadius n * z / logRatio n j)) := by
  rcases le_or_gt 0 (logRatio n j) with h | h
  · rw [abs_of_nonneg h]
    congr 1
    ring
  · rw [abs_of_neg h, div_neg, neg_mul, sinc_neg]
    congr 1
    ring

private theorem boxWidths_sinc_product (n : ℕ) (z : ℝ) :
    ((boxWidths n).map (fun A ↦ sinc (A * z))).prod =
      ∏ j ∈ properPrimePowers n, sinc (π * (windowRadius n * z / logRatio n j)) ^ 2 := by
  rw [← Finset.sort_toFinset (properPrimePowers n) (· ≤ ·),
    List.prod_toFinset _ (Finset.sort_nodup (properPrimePowers n) (· ≤ ·)), boxWidths]
  generalize (properPrimePowers n).sort = powers
  induction powers with
  | nil => rfl
  | cons j powers ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, sinc_boxWidth, ih]

/-- The box convolutions multiply the base profile by the squared sinc factors. -/
theorem K_eq_integral (n : ℕ) (t : ℝ) :
    K n t = ∫ z in (0 : ℝ)..1, verticalProfile n z * cos (t * z) := by
  rw [K, uniformBoxConvolutions_eq_integral _ (boxWidths_pos n)]
  simp only [verticalProfile, boxWidths_sinc_product]

private theorem cosineIntegral_tendsto_zero {w : ℝ → ℝ} (hw : Continuous w) :
    Tendsto (fun t ↦ ∫ z in (0 : ℝ)..1, w z * cos (t * z)) atTop (𝓝 0) := by
  let c : ℝ := 2 * π
  let f := (Ioc (0 : ℝ) 1).indicator (fun z ↦ (w z : ℂ))
  have hc : 0 < c := mul_pos two_pos pi_pos
  have hscale : Tendsto (fun t : ℝ ↦ t / c) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hc).mpr tendsto_id
  have h := ((Real.zero_at_infty_fourier f).mono_left atTop_le_cocompact).comp hscale
  have hre : Tendsto (fun t : ℝ ↦ (𝓕 f (t / c)).re) atTop (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp h
  refine hre.congr (fun t ↦ ?_)
  rw [fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le zero_le_one]
  let g (z : ℝ) : ℂ := Complex.exp (↑(-2 * π * z * (t / c)) * Complex.I) * (w z : ℂ)
  have hg : IntegrableOn g (Ioc (0 : ℝ) 1) := by
    have hcont : Continuous g := by unfold g; fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf : (∫ z : ℝ, Complex.exp (↑(-2 * π * z * (t / c)) * Complex.I) • f z) =
      ∫ z in Ioc (0 : ℝ) 1, g z := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1 with z
    by_cases hz : z ∈ Ioc (0 : ℝ) 1 <;> simp [f, g, hz, smul_eq_mul]
  rw [hf]
  change Complex.reCLM (∫ z in Ioc (0 : ℝ) 1, g z) = _
  rw [← Complex.reCLM.integral_comp_comm hg]
  congr 1 with z
  have hangle : -2 * π * z * (t / c) = -(t * z) := by
    dsimp [c]
    field_simp [pi_ne_zero]
  change (Complex.exp (↑(-2 * π * z * (t / c)) * Complex.I) * (w z : ℂ)).re = _
  rw [hangle, Complex.mul_re, Complex.exp_ofReal_mul_I_re, cos_neg, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, mul_comm]

/-- The cosine transform of the integrable vertical profile vanishes at infinity. -/
theorem K_tendsto_zero (n : ℕ) : Tendsto (K n) atTop (𝓝 0) := by
  exact (cosineIntegral_tendsto_zero (verticalProfile_continuous n)).congr
    (fun t ↦ (K_eq_integral n t).symm)

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.K_eq_integral' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.K_eq_integral

/-- info: 'LegendreConjecture.ExactCosineCriterion.K_tendsto_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.K_tendsto_zero
