module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The logarithmic test-function transform and its Fourier representation. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Metric Set
open scoped FourierTransform

/-- The logarithmic transform of a real test function. -/
@[expose] noncomputable def logTransform (F : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ y : ℝ, Complex.exp ((s - 1 / 2) * y) * F y

/-- A continuous, compactly supported test function has an entire logarithmic transform. -/
theorem analytic_logTransform {F : ℝ → ℝ} (hc : Continuous F) (hs : HasCompactSupport F)
    (s : ℂ) : AnalyticAt ℂ (logTransform F) s := by
  apply Differentiable.analyticAt _ s
  intro z
  let K (w : ℂ) (y : ℝ) : ℂ := Complex.exp ((w - 1 / 2) * y) * F y
  let D (w : ℂ) (y : ℝ) : ℂ := Complex.exp ((w - 1 / 2) * y) * y * F y
  have hK (w : ℂ) : Continuous (K w) := by
    unfold K
    fun_prop
  have hDNorm : Continuous (fun p : ℂ × ℝ ↦ ‖D p.1 p.2‖) := by
    unfold D
    fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z 1).prod hs).bddAbove_image hDNorm.continuousOn
  let bound : ℝ → ℝ := (tsupport F).indicator (fun _ ↦ M)
  have hbound : Integrable bound :=
    (integrableOn_const hs.measure_lt_top.ne).integrable_indicator hs.isClosed.measurableSet
  have hKz : Integrable (K z) :=
    (hK z).integrable_of_hasCompactSupport
      ((hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left)
  have hDz : Continuous (D z) := by
    unfold D
    fun_prop
  have hderiv (w : ℂ) (y : ℝ) : HasDerivAt (fun v ↦ K v y) (D w y) w := by
    have hlinear : HasDerivAt (fun v : ℂ ↦ (v - 1 / 2) * (y : ℂ)) (y : ℂ) w := by
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id w).sub_const (1 / 2)).mul_const (y : ℂ)
    exact ((Complex.hasDerivAt_exp _).comp w hlinear).mul_const (F y : ℂ)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := D)
    (bound := bound) (ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w ↦ (hK w).aestronglyMeasurable) hKz
    hDz.aestronglyMeasurable (ae_of_all _ fun y w hw ↦ ?_) hbound
    (ae_of_all _ fun y w _ ↦ hderiv w y)).2.differentiableAt
  by_cases hy : y ∈ tsupport F
  · rw [show bound y = M from indicator_of_mem hy _]
    have hp : (w, y) ∈ closedBall z 1 ×ˢ tsupport F := ⟨ball_subset_closedBall hw, hy⟩
    exact hM (mem_image_of_mem _ hp)
  · simp [D, bound, hy, image_eq_zero_of_notMem_tsupport hy]

/-- On the line `re s = 2`, the transform is the Fourier transform of the weighted test function. -/
theorem logTransform_vertical (F : ℝ → ℝ) (u : ℝ) :
    logTransform F (2 - (2 * Real.pi * u : ℝ) * Complex.I) =
      𝓕 (fun y : ℝ ↦ (↑(Real.exp (3 / 2 * y) * F y) : ℂ)) u := by
  rw [logTransform, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_div]
  ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.logTransform' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.logTransform

/-- info: 'LegendreConjecture.OneSidedZeros.analytic_logTransform' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.analytic_logTransform

/-- info: 'LegendreConjecture.OneSidedZeros.logTransform_vertical' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.logTransform_vertical
