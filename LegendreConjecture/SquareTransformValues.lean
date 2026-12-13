module

public import LegendreConjecture.SquareTest
public import LegendreConjecture.LogTransform
public import LegendreConjecture.TrivialResidues
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real parts of the square-test transform at the pole and the zeros. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real

private theorem squareTransform_re {η : ℝ → ℝ} (hη : SmoothBump η) (n : ℕ) (t : ℝ)
    (s : ℂ) :
    (logTransform (squareTest η n t) s).re =
      ∫ v in (-1 : ℝ)..1, η v * kernel (height n * v) t *
        (exp ((s.re - 1 / 2) * (log (squareCenter n) + v)) *
          cos (s.im * (log (squareCenter n) + v))) := by
  let L := log (squareCenter n)
  let F (y : ℝ) : ℂ := Complex.exp ((s - 1 / 2) * y) * squareTest η n t y
  have hsmooth := (squareTest_smooth hη n t).continuous
  have hc : Continuous F := by
    unfold F
    fun_prop
  have hF : Integrable F := hc.integrable_of_hasCompactSupport
    (((squareTest_compact hη n t).comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left)
  have hsupport (y : ℝ) (hy : y ∉ Set.Ioc (L - 1) (L + 1)) : (F y).re = 0 := by
    have hdist : 1 ≤ |y - L| := le_of_not_gt fun h ↦ hy
      ⟨by linarith only [(abs_lt.mp h).1], by linarith only [(abs_lt.mp h).2]⟩
    simp [F, squareTest_zero hη hdist]
  calc
    _ = ∫ y, (F y).re := (integral_re hF).symm
    _ = ∫ y in L - 1..L + 1, (F y).re := by
      rw [intervalIntegral.integral_of_le (by linarith : L - 1 ≤ L + 1)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupport).symm
    _ = ∫ v in (-1 : ℝ)..1, (F (L + v)).re := by
      simpa only [sub_eq_add_neg] using
        (intervalIntegral.integral_comp_add_left (a := (-1 : ℝ)) (b := 1)
          (fun y ↦ (F y).re) L).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro v _
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      simp [F, squareTest, L, hhalf, Complex.mul_re, Complex.mul_im, Complex.exp_re,
        mul_comm]

theorem transform_pole {η : ℝ → ℝ} (hη : SmoothBump η) (n : ℕ) (t : ℝ) :
    (logTransform (squareTest η n t) 1).re = poleContribution (poleProfile η) n t := by
  have hc : 0 < squareCenter n := by unfold squareCenter; positivity
  have hroot : exp (log (squareCenter n) / 2) = sqrt (squareCenter n) := by
    rw [← log_sqrt hc.le, exp_log (sqrt_pos.mpr hc)]
  rw [squareTransform_re hη, poleContribution, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only [Complex.one_re, Complex.one_im, zero_mul, cos_zero, mul_one, poleProfile]
  rw [show (1 - 1 / 2 : ℝ) * (log (squareCenter n) + v) =
      log (squareCenter n) / 2 + v / 2 by ring, exp_add, hroot]
  ring

theorem transform_trivial {η : ℝ → ℝ} (hη : SmoothBump η) {n : ℕ} (hn : 4 ≤ n) (t : ℝ) :
    HasSum (fun k : ℕ ↦ (logTransform (squareTest η n t) (-2 * ((k : ℂ) + 1))).re)
      (trivialContribution η n t) := by
  simpa [squareTransform_re hη, Complex.mul_re, Complex.mul_im] using
    trivial_residues hη.smooth.continuous hn t

theorem transform_critical {η : ℝ → ℝ} (hη : SmoothBump η) (n : ℕ) (t : ℝ)
    {s : ℂ} (hs : s.re = 1 / 2) :
    (logTransform (squareTest η n t) s).re =
      ∫ v in (-1 : ℝ)..1, η v * kernel (height n * v) t *
        Real.cos (s.im * (Real.log (squareCenter n) + v)) := by
  simp only [squareTransform_re hη, hs, sub_self, zero_mul, exp_zero, one_mul]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.transform_pole' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.transform_pole

/-- info: 'LegendreConjecture.OneSidedZeros.transform_trivial' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.transform_trivial

/-- info: 'LegendreConjecture.OneSidedZeros.transform_critical' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.transform_critical
