module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Gaussian-smoothed uniform window and its mass and moment bounds. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Real Set

local notation "pairGaussian" => (fun x : ℝ ↦ √(2 / π) * exp (-2 * x ^ 2))

private theorem pairGaussian_pos (x : ℝ) : 0 < pairGaussian x := by positivity

private theorem integrable_pairGaussian : Integrable pairGaussian :=
  (integrable_exp_neg_mul_sq two_pos).const_mul _

private theorem integral_pairGaussian : (∫ x, pairGaussian x) = 1 := by
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  rw [show 2 / π * (π / 2) = 1 by field_simp, Real.sqrt_one]

/-- The convolution of the uniform density on `[-M/2, M/2]` with the Gaussian
density of variance `1/4`. -/
def pairWindow (M x : ℝ) : ℝ :=
  (∫ t in -(M / 2)..M / 2, pairGaussian (x - t)) / M

variable {M : ℝ}

theorem continuous_pairWindow (_hM : 1 ≤ M) : Continuous (pairWindow M) := by
  let F : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, pairGaussian t
  have hF : Continuous F := integrable_pairGaussian.continuous_primitive 0
  have heq (x : ℝ) :
      pairWindow M x = (F (x - -(M / 2)) - F (x - M / 2)) / M := by
    rw [pairWindow, intervalIntegral.integral_comp_sub_left pairGaussian]
    congr 1
    exact (intervalIntegral.integral_interval_sub_left
      integrable_pairGaussian.intervalIntegrable integrable_pairGaussian.intervalIntegrable).symm
  simp only [funext heq]
  exact ((hF.comp (continuous_id.sub continuous_const)).sub
    (hF.comp (continuous_id.sub continuous_const))).div_const M

private theorem pairWindow_pos (hM : 1 ≤ M) (x : ℝ) : 0 < pairWindow M x := by
  unfold pairWindow
  apply div_pos _ (by linarith)
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((show Continuous (fun t ↦ pairGaussian (x - t)) by fun_prop).intervalIntegrable _ _)
    (fun t ↦ pairGaussian_pos (x - t)) (by linarith)

theorem pairWindow_nonneg (hM : 1 ≤ M) (x : ℝ) : 0 ≤ pairWindow M x :=
  (pairWindow_pos hM x).le

theorem pairWindow_le (hM : 1 ≤ M) (x : ℝ) : pairWindow M x ≤ 1 / M := by
  unfold pairWindow
  apply div_le_div_of_nonneg_right _ (by linarith)
  rw [intervalIntegral.integral_comp_sub_left pairGaussian,
    intervalIntegral.integral_of_le (show x - M / 2 ≤ x - -(M / 2) by linarith),
    ← integral_pairGaussian]
  exact setIntegral_le_integral integrable_pairGaussian
    (Eventually.of_forall fun t ↦ (pairGaussian_pos t).le)

private theorem window_average (hM : 1 ≤ M) {f : ℝ → ℝ}
    (hf : Continuous f) (hi : Integrable f) :
    Integrable (fun x ↦ (∫ t in -(M / 2)..M / 2, f (x - t)) / M) ∧
      (∫ x, (∫ t in -(M / 2)..M / 2, f (x - t)) / M) = ∫ x, f x := by
  let ν := volume.restrict (Ioc (-(M / 2)) (M / 2))
  have hν : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hprod : Integrable (fun z : ℝ × ℝ ↦ f (z.2 - z.1)) (ν.prod volume) := by
    apply (integrable_prod_iff (show Continuous (fun z : ℝ × ℝ ↦ f (z.2 - z.1)) by
      fun_prop).aestronglyMeasurable).2
    refine ⟨Eventually.of_forall fun t ↦ hi.comp_sub_right t, ?_⟩
    simp_rw [integral_sub_right_eq_self (fun x ↦ ‖f x‖)]
    exact integrable_const _
  simp only [intervalIntegral.integral_of_le (show -(M / 2) ≤ M / 2 by linarith)]
  constructor
  · exact hprod.integral_prod_right.div_const M
  · rw [integral_div]
    change (∫ x, ∫ t, f (x - t) ∂ν) / M = ∫ x, f x
    rw [← integral_integral_swap (f := fun t x ↦ f (x - t)) hprod]
    simp_rw [integral_sub_right_eq_self f]
    rw [integral_const, smul_eq_mul]
    have hmass : ν.real univ = M := by
      rw [show ν.real univ = volume.real (Ioc (-(M / 2)) (M / 2)) by simp [ν, measureReal_def],
        Real.volume_real_Ioc_of_le (by linarith)]
      ring
    rw [hmass, mul_comm, mul_div_cancel_right₀ _ (show M ≠ 0 by linarith)]

theorem integrable_pairWindow (hM : 1 ≤ M) : Integrable (pairWindow M) :=
  (window_average hM (by fun_prop) integrable_pairGaussian).1

theorem integral_pairWindow (hM : 1 ≤ M) : (∫ x, pairWindow M x) = 1 :=
  (window_average hM (by fun_prop) integrable_pairGaussian).2.trans integral_pairGaussian

private theorem abs_mul_pairGaussian_le (x : ℝ) :
    |x| * pairGaussian x ≤ √(2 / π) / 2 * exp (-1 * x ^ 2) := by
  have hx : 2 * |x| ≤ exp (x ^ 2) := by
    calc
      _ ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (x ^ 2)
  calc
    _ = (√(2 / π) / 2) * (2 * |x|) * exp (-2 * x ^ 2) := by dsimp; ring
    _ ≤ (√(2 / π) / 2) * exp (x ^ 2) * exp (-2 * x ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← exp_add, show x ^ 2 + -2 * x ^ 2 = -1 * x ^ 2 by ring]

private theorem integrable_abs_mul_pairGaussian :
    Integrable (fun x ↦ |x| * pairGaussian x) := by
  apply ((integrable_exp_neg_mul_sq one_pos).const_mul (√(2 / π) / 2)).mono'
    (by fun_prop)
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg x) (pairGaussian_pos x).le)]
    exact abs_mul_pairGaussian_le x

private theorem integral_abs_mul_pairGaussian_le : (∫ x, |x| * pairGaussian x) ≤ 1 := by
  calc
    _ ≤ ∫ x : ℝ, (√(2 / π) / 2) * exp (-1 * x ^ 2) :=
      integral_mono integrable_abs_mul_pairGaussian
        ((integrable_exp_neg_mul_sq one_pos).const_mul _) abs_mul_pairGaussian_le
    _ = √2 / 2 := by
      rw [integral_const_mul, integral_gaussian, div_one, div_mul_eq_mul_div,
        ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ pi_ne_zero]
    _ ≤ _ := by
      have h : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith

private theorem pairWindow_moment_majorant (hM : 1 ≤ M) (x : ℝ) :
    |x| * pairWindow M x ≤
      (∫ t in -(M / 2)..M / 2, (|x - t| + M / 2) * pairGaussian (x - t)) / M := by
  rw [pairWindow, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply intervalIntegral.integral_mono_on (by linarith)
  · exact (show Continuous (fun t ↦ |x| * pairGaussian (x - t)) by fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun t ↦ (|x - t| + M / 2) * pairGaussian (x - t)) by
      fun_prop).intervalIntegrable _ _
  · intro t ht
    apply mul_le_mul_of_nonneg_right _ (pairGaussian_pos (x - t)).le
    have habs : |t| ≤ M / 2 := abs_le.mpr ht
    calc
      |x| = |(x - t) + t| := by rw [sub_add_cancel]
      _ ≤ |x - t| + |t| := abs_add_le _ _
      _ ≤ |x - t| + M / 2 := add_le_add_right habs _

private theorem integrable_pairGaussian_moment_majorant (M : ℝ) :
    Integrable (fun x ↦ (|x| + M / 2) * pairGaussian x) := by
  simp only [add_mul]
  exact integrable_abs_mul_pairGaussian.add (integrable_pairGaussian.const_mul _)

theorem integrable_abs_mul_pairWindow (hM : 1 ≤ M) :
    Integrable (fun x ↦ |x| * pairWindow M x) := by
  apply (window_average hM (by fun_prop) (integrable_pairGaussian_moment_majorant M)).1.mono'
    (continuous_abs.mul (continuous_pairWindow hM)).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by
    change ‖|x| * pairWindow M x‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg x) (pairWindow_nonneg hM x))]
    exact pairWindow_moment_majorant hM x

theorem integral_abs_mul_pairWindow_le (hM : 1 ≤ M) :
    (∫ x, |x| * pairWindow M x) ≤ 2 * M := by
  have havg := window_average hM (by fun_prop) (integrable_pairGaussian_moment_majorant M)
  calc
    _ ≤ ∫ x, (∫ t in -(M / 2)..M / 2, (|x - t| + M / 2) * pairGaussian (x - t)) / M :=
      integral_mono (integrable_abs_mul_pairWindow hM) havg.1 (pairWindow_moment_majorant hM)
    _ = (∫ x, |x| * pairGaussian x) + M / 2 := by
      rw [havg.2]
      simp_rw [add_mul]
      rw [integral_add integrable_abs_mul_pairGaussian (integrable_pairGaussian.const_mul _),
        integral_const_mul, integral_pairGaussian, mul_one]
    _ ≤ _ := by linarith [integral_abs_mul_pairGaussian_le]

private theorem pairWindow_sq_le (hM : 1 ≤ M) (x : ℝ) :
    pairWindow M x ^ 2 ≤ (1 / M) * pairWindow M x := by
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (pairWindow_le hM x) (pairWindow_nonneg hM x)

theorem integrable_pairWindow_sq (hM : 1 ≤ M) : Integrable (fun x ↦ pairWindow M x ^ 2) :=
  ((integrable_pairWindow hM).const_mul (1 / M)).mono'
    ((continuous_pairWindow hM).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pairWindow_sq_le hM x)

theorem integral_pairWindow_sq_pos (hM : 1 ≤ M) : 0 < ∫ x, pairWindow M x ^ 2 :=
  (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) (integrable_pairWindow_sq hM)).2
    (IsOpen.measure_pos volume ((continuous_pairWindow hM).pow 2).isOpen_support
      ⟨0, pow_ne_zero _ (pairWindow_pos hM 0).ne'⟩)

theorem integral_pairWindow_sq_le (hM : 1 ≤ M) : (∫ x, pairWindow M x ^ 2) ≤ 1 / M := by
  calc
    _ ≤ ∫ x, (1 / M) * pairWindow M x :=
      integral_mono (integrable_pairWindow_sq hM) ((integrable_pairWindow hM).const_mul _)
        (pairWindow_sq_le hM)
    _ = _ := by rw [integral_const_mul, integral_pairWindow hM, mul_one]

theorem continuous_pairWindow_sub (hM : 1 ≤ M) (a : ℝ) :
    Continuous (fun x ↦ pairWindow M (x - a)) :=
  (continuous_pairWindow hM).comp (continuous_id.sub continuous_const)

theorem pairWindow_nonneg_sub (hM : 1 ≤ M) (a x : ℝ) : 0 ≤ pairWindow M (x - a) :=
  pairWindow_nonneg hM (x - a)

theorem pairWindow_le_sub (hM : 1 ≤ M) (a x : ℝ) : pairWindow M (x - a) ≤ 1 / M :=
  pairWindow_le hM (x - a)

theorem integrable_pairWindow_sub (hM : 1 ≤ M) (a : ℝ) :
    Integrable (fun x ↦ pairWindow M (x - a)) :=
  (integrable_pairWindow hM).comp_sub_right a

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.integral_pairWindow' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_pairWindow

/-- info: 'LegendreConjecture.OneSidedZeros.integral_abs_mul_pairWindow_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_abs_mul_pairWindow_le

/-- info: 'LegendreConjecture.OneSidedZeros.integral_pairWindow_sq_pos' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_pairWindow_sq_pos

/-- info: 'LegendreConjecture.OneSidedZeros.integral_pairWindow_sq_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_pairWindow_sq_le
