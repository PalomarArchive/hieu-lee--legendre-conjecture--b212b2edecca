module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shape preservation for the vertical weights of the one-sided zero criterion. -/

@[expose] public section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Real Set

/-- The convolution with the uniform probability density on `[-A,A]` for `A > 0`. -/
noncomputable def uniformBoxAverage (A : ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in (x - A)..(x + A), G t) / (2 * A)

theorem hasDerivAt_uniformBoxAverage {G : ℝ → ℝ} (hG : Continuous G) (A x : ℝ) :
    HasDerivAt (uniformBoxAverage A G) ((G (x + A) - G (x - A)) / (2 * A)) x := by
  have hprimitive (y : ℝ) :
      HasDerivAt (fun z ↦ ∫ t in (0 : ℝ)..z, G t) (G y) y :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hright := (hprimitive (x + A)).comp x ((hasDerivAt_id x).add_const A)
  have hleft := (hprimitive (x - A)).comp x ((hasDerivAt_id x).sub_const A)
  have heq : uniformBoxAverage A G = fun z ↦
      ((∫ t in (0 : ℝ)..(z + A), G t) - ∫ t in (0 : ℝ)..(z - A), G t) / (2 * A) := by
    funext z
    rw [uniformBoxAverage, intervalIntegral.integral_interval_sub_left
      (hG.intervalIntegrable 0 _) (hG.intervalIntegrable 0 _)]
  rw [heq]
  simpa only [Function.comp_apply, id_eq, mul_one, Pi.sub_apply] using
    (hright.sub hleft).div_const (2 * A)

private theorem le_of_abs_le_of_even_antitone {G : ℝ → ℝ}
    (heven : G.Even) (hmono : AntitoneOn G (Ici 0)) {x y : ℝ}
    (hxy : |x| ≤ |y|) : G y ≤ G x := by
  have habs (z : ℝ) : G |z| = G z := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz, heven]
  simpa only [habs] using hmono (abs_nonneg x) (abs_nonneg y) hxy

theorem uniformBoxAverage_preserves_shape {G : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hG : Continuous G) (heven : G.Even) (hmono : AntitoneOn G (Ici 0)) :
    Continuous (uniformBoxAverage A G) ∧ (uniformBoxAverage A G).Even ∧
      AntitoneOn (uniformBoxAverage A G) (Ici 0) := by
  have hd : Differentiable ℝ (uniformBoxAverage A G) :=
    fun x ↦ (hasDerivAt_uniformBoxAverage hG A x).differentiableAt
  refine ⟨hd.continuous, ?_, ?_⟩
  · intro x
    unfold uniformBoxAverage
    congr 1
    rw [show -x - A = -(x + A) by ring, show -x + A = -(x - A) by ring,
      ← intervalIntegral.integral_comp_neg (a := x - A) (b := x + A) G]
    exact intervalIntegral.integral_congr (fun t _ ↦ heven t)
  · apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn
      hd.differentiableOn
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hasDerivAt_uniformBoxAverage hG A x).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply sub_nonpos.mpr (le_of_abs_le_of_even_antitone heven hmono _)
    rw [abs_of_nonneg (by positivity : 0 ≤ x + A), abs_le]
    constructor <;> linarith

/-- Successive uniform box convolutions, with multiplicity given by the list. -/
noncomputable def uniformBoxConvolutions (widths : List ℝ) (G : ℝ → ℝ) : ℝ → ℝ :=
  widths.foldr uniformBoxAverage G

theorem uniformBoxConvolutions_preserve_shape {G : ℝ → ℝ} {widths : List ℝ}
    (hwidths : ∀ A ∈ widths, 0 < A) (hG : Continuous G) (heven : G.Even)
    (hmono : AntitoneOn G (Ici 0)) :
    Continuous (uniformBoxConvolutions widths G) ∧
      (uniformBoxConvolutions widths G).Even ∧
      AntitoneOn (uniformBoxConvolutions widths G) (Ici 0) := by
  induction widths with
  | nil => exact ⟨hG, heven, hmono⟩
  | cons A widths ih =>
    obtain ⟨hc, he, hm⟩ := ih (fun w hw ↦ hwidths w (List.mem_cons_of_mem A hw))
    exact uniformBoxAverage_preserves_shape (hwidths A List.mem_cons_self) hc he hm

theorem uniformBoxConvolutions_sub_nonneg {G : ℝ → ℝ} {widths : List ℝ} {V b : ℝ}
    (hwidths : ∀ A ∈ widths, 0 < A) (hG : Continuous G) (heven : G.Even)
    (hmono : AntitoneOn G (Ici 0)) (hV : 0 ≤ V) (hb : 0 ≤ b) :
    0 ≤ uniformBoxConvolutions widths G (V - b) -
      uniformBoxConvolutions widths G (V + b) := by
  obtain ⟨_, he, hm⟩ := uniformBoxConvolutions_preserve_shape hwidths hG heven hmono
  apply sub_nonneg.mpr (le_of_abs_le_of_even_antitone he hm _)
  rw [abs_of_nonneg (add_nonneg hV hb), abs_le]
  constructor <;> linarith

/-- The cosine transform of the base frequency weight on `[0,1]`. -/
noncomputable def baseVerticalKernel (t : ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..(1 / 2), (1 - 3 * v / 2) * cos (t * v)) +
    ∫ v in (1 / 2 : ℝ)..1, ((1 - v) ^ 2 / (2 * v)) * cos (t * v)

private theorem hasDerivAt_cosineIntegral {w : ℝ → ℝ} {a b : ℝ}
    (hw : ContinuousOn w (uIcc a b)) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ v in a..b, w v * cos (x * v))
      (∫ v in a..b, -(w v * v) * sin (t * v)) t := by
  have hcos (x : ℝ) : IntervalIntegrable (fun v ↦ w v * cos (x * v)) volume a b :=
    (hw.mul (by fun_prop)).intervalIntegrable
  have hsin : IntervalIntegrable (fun v ↦ -(w v * v) * sin (t * v)) volume a b :=
    (((hw.mul continuous_id.continuousOn).neg).mul (by fun_prop)).intervalIntegrable
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun x v ↦ -(w v * v) * sin (x * v))
    (bound := fun v ↦ |w v * v|) (s := univ) univ_mem
    (Eventually.of_forall fun x ↦ (intervalIntegrable_iff.mp (hcos x)).aestronglyMeasurable)
    (hcos t) (intervalIntegrable_iff.mp hsin).aestronglyMeasurable ?_
    ((hw.mul continuous_id.continuousOn).abs.intervalIntegrable) ?_).2
  · exact Eventually.of_forall fun v _ x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  · exact Eventually.of_forall fun v _ x _ ↦ by
      have h := (((hasDerivAt_id x).mul_const v).cos).const_mul (w v)
      simpa only [id_eq, one_mul,
        show w v * (-sin (x * v) * v) = -(w v * v) * sin (x * v) by ring] using h

private theorem integral_quadratic_mul_sin (a b c d e t : ℝ) (ht : t ≠ 0) :
    let P := fun v ↦ a * v ^ 2 + b * v + c
    let F := fun v ↦ -(P v) * cos (t * v) / t +
      (2 * a * v + b) * sin (t * v) / t ^ 2 + 2 * a * cos (t * v) / t ^ 3
    (∫ v in d..e, P v * sin (t * v)) = F e - F d := by
  dsimp
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro v _
  have hv := hasDerivAt_id v
  have hp := (((hv.mul hv).const_mul a).add (hv.const_mul b)).add_const c
  have hq := (hv.const_mul (2 * a)).add_const b
  have hcos := (hv.const_mul t).cos
  have hsin := (hv.const_mul t).sin
  have h := (((hp.neg.mul hcos).div_const t).add ((hq.mul hsin).div_const (t ^ 2))).add
    ((hcos.const_mul (2 * a)).div_const (t ^ 3))
  convert h using 1
  · funext z
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, id_eq, pow_two]
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, id_eq, pow_two]
    field_simp
    ring

private theorem baseVerticalKernel_sineMoment (t : ℝ) (ht : t ≠ 0) :
    (∫ v in (0 : ℝ)..(1 / 2), ((1 - 3 * v / 2) * v) * sin (t * v)) +
      (∫ v in (1 / 2 : ℝ)..1, (((1 - v) ^ 2 / (2 * v)) * v) * sin (t * v)) =
      2 * (1 - cos (t / 2)) ^ 2 / t ^ 3 := by
  have hlo : (∫ v in (0 : ℝ)..(1 / 2), ((1 - 3 * v / 2) * v) * sin (t * v)) =
      ∫ v in (0 : ℝ)..(1 / 2), (-(3 / 2) * v ^ 2 + v + 0) * sin (t * v) := by
    apply intervalIntegral.integral_congr
    intro v _
    ring
  have hhi : (∫ v in (1 / 2 : ℝ)..1, (((1 - v) ^ 2 / (2 * v)) * v) * sin (t * v)) =
      ∫ v in (1 / 2 : ℝ)..1, ((1 / 2) * v ^ 2 + (-1) * v + 1 / 2) * sin (t * v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hv
    have hv0 : v ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hv.1)
    field_simp
    ring
  rw [hlo, hhi]
  have h₁ := integral_quadratic_mul_sin (-(3 / 2)) 1 0 0 (1 / 2) t ht
  have h₂ := integral_quadratic_mul_sin (1 / 2) (-1) (1 / 2) (1 / 2) 1 t ht
  simp only [one_mul] at h₁
  rw [h₁, h₂]
  simp only [mul_zero, mul_one, cos_zero, sin_zero, show t * (1 / 2) = t / 2 by ring]
  have hcos : cos t = 2 * cos (t / 2) ^ 2 - 1 :=
    (congrArg cos (show t = 2 * (t / 2) by ring)).trans (cos_two_mul (t / 2))
  rw [hcos]
  field_simp
  ring

private theorem hasDerivAt_baseVerticalKernel_integral (t : ℝ) :
    HasDerivAt baseVerticalKernel
      (-((∫ v in (0 : ℝ)..(1 / 2), ((1 - 3 * v / 2) * v) * sin (t * v)) +
        (∫ v in (1 / 2 : ℝ)..1, (((1 - v) ^ 2 / (2 * v)) * v) * sin (t * v)))) t := by
  have hlo : ContinuousOn (fun v : ℝ ↦ 1 - 3 * v / 2) (uIcc 0 (1 / 2)) := by fun_prop
  have hhi : ContinuousOn (fun v : ℝ ↦ (1 - v) ^ 2 / (2 * v)) (uIcc (1 / 2) 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro v hv
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hv
    have hv0 : 0 < v := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hv.1
    positivity
  convert (hasDerivAt_cosineIntegral hlo t).add (hasDerivAt_cosineIntegral hhi t) using 1
  · funext x
    simp only [baseVerticalKernel, Pi.add_apply]
  · simp only [neg_mul, intervalIntegral.integral_neg, neg_add]

theorem hasDerivAt_baseVerticalKernel {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt baseVerticalKernel (-(2 * (1 - cos (t / 2)) ^ 2 / t ^ 3)) t := by
  rw [← baseVerticalKernel_sineMoment t ht]
  exact hasDerivAt_baseVerticalKernel_integral t

theorem baseVerticalKernel_shape :
    Continuous baseVerticalKernel ∧ baseVerticalKernel.Even ∧
      AntitoneOn baseVerticalKernel (Ici 0) := by
  have hd : Differentiable ℝ baseVerticalKernel :=
    fun t ↦ (hasDerivAt_baseVerticalKernel_integral t).differentiableAt
  refine ⟨hd.continuous, ?_, ?_⟩
  · intro t
    simp only [baseVerticalKernel, neg_mul, cos_neg]
  · apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn
      hd.differentiableOn
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hasDerivAt_baseVerticalKernel ht.ne').deriv, neg_nonpos]
    positivity

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.hasDerivAt_uniformBoxAverage' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.hasDerivAt_uniformBoxAverage

/-- info: 'LegendreConjecture.OneSidedZeros.uniformBoxAverage_preserves_shape' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.uniformBoxAverage_preserves_shape

/-- info: 'LegendreConjecture.OneSidedZeros.uniformBoxConvolutions_preserve_shape' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.uniformBoxConvolutions_preserve_shape

/-- info: 'LegendreConjecture.OneSidedZeros.uniformBoxConvolutions_sub_nonneg' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.uniformBoxConvolutions_sub_nonneg

/-- info: 'LegendreConjecture.OneSidedZeros.hasDerivAt_baseVerticalKernel' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.hasDerivAt_baseVerticalKernel

/-- info: 'LegendreConjecture.OneSidedZeros.baseVerticalKernel_shape' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.baseVerticalKernel_shape
