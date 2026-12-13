module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A second-difference estimate for the complex powers in the zeta series. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Set

@[expose] noncomputable def powerDifference (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * (k : ℂ) + 1) ^ (-s)) - 2 * ((2 * (k : ℂ) + 2) ^ (-s)) +
    ((2 * (k : ℂ) + 3) ^ (-s))

private theorem hasDerivAt_positive_cpow {x : ℝ} (hx : 0 < x) (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x :=
  (Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hx)).hasDerivAt.comp_ofReal

/-- Two unit differences give summable decay throughout `-1 / 2 ≤ s.re`. -/
theorem norm_powerDifference_le (k : ℕ) {s : ℂ} (hs : -(1 / 2 : ℝ) ≤ s.re) :
    ‖powerDifference k s‖ ≤ (1 + ‖s‖) ^ 2 * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  let a : ℝ := 2 * (k : ℝ) + 1
  let f (x : ℝ) : ℂ := (x : ℂ) ^ (-s)
  let f' (x : ℝ) : ℂ := -s * (x : ℂ) ^ (-s - 1)
  let f'' (x : ℝ) : ℂ := -s * (-s - 1) * (x : ℂ) ^ (-s - 1 - 1)
  let C := (1 + ‖s‖) ^ 2 * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  have ha : (k : ℝ) + 1 ≤ a := by
    dsimp [a]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha' : 1 ≤ (k : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hxpos (x : ℝ) (hx : a ≤ x) : 0 < x := by linarith
  have hf (x : ℝ) (hx : a ≤ x) : HasDerivAt f (f' x) x :=
    hasDerivAt_positive_cpow (hxpos x hx) (-s)
  have hf' (x : ℝ) (hx : a ≤ x) : HasDerivAt f' (f'' x) x := by
    simpa only [f'', mul_assoc] using
      (hasDerivAt_positive_cpow (hxpos x hx) (-s - 1)).const_mul (-s)
  have hbound (x : ℝ) (hx : a ≤ x) : ‖f'' x‖ ≤ C := by
    have hexp : (-s - 1 - 1).re ≤ -(3 / 2 : ℝ) := by
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith
    have hpow : x ^ (-s - 1 - 1).re ≤ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le (ha'.trans (ha.trans hx)) hexp).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith) (ha.trans hx) (by norm_num))
    have hcoef : ‖-s‖ * ‖-s - 1‖ ≤ (1 + ‖s‖) ^ 2 := by
      rw [pow_two]
      apply mul_le_mul (by rw [norm_neg]; linarith) _ (norm_nonneg _) (by positivity)
      simpa only [norm_neg, norm_one, add_comm] using norm_sub_le (-s) (1 : ℂ)
    simp only [f'', norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hxpos x hx)]
    exact mul_le_mul hcoef hpow (Real.rpow_nonneg (hxpos x hx).le _) (by positivity)
  have hdifference (x : ℝ) (hx : a ≤ x) : ‖f' (x + 1) - f' x‖ ≤ C := by
    have h := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y (hy : y ∈ Icc x (x + 1)) ↦ (hf' y (hx.trans hy.1)).hasDerivWithinAt)
      (fun y (hy : y ∈ Icc x (x + 1)) ↦ hbound y (hx.trans hy.1))
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    simpa using h
  let g (x : ℝ) := f (x + 1) - f x
  have hg (x : ℝ) (hx : a ≤ x) : HasDerivAt g (f' (x + 1) - f' x) x := by
    have hshift : HasDerivAt (fun t ↦ f (t + 1)) (f' (x + 1)) x := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hf (x + 1) (by linarith)).scomp x ((hasDerivAt_id x).add_const 1)
    exact hshift.sub (hf x hx)
  have h := (convex_Icc a (a + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (hx : x ∈ Icc a (a + 1)) ↦ (hg x hx.1).hasDerivWithinAt)
    (fun x (hx : x ∈ Icc a (a + 1)) ↦ hdifference x hx.1)
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  have ha₁ : (a : ℂ) = 2 * (k : ℂ) + 1 := by simp [a]
  have ha₂ : ((a + 1 : ℝ) : ℂ) = 2 * (k : ℂ) + 2 := by
    rw [Complex.ofReal_add, ha₁]
    simp
    ring
  have ha₃ : ((a + 1 + 1 : ℝ) : ℂ) = 2 * (k : ℂ) + 3 := by
    rw [Complex.ofReal_add, ha₂]
    simp
    ring
  have hterm : g (a + 1) - g a = powerDifference k s := by
    dsimp [g, f, powerDifference]
    rw [ha₁, ha₂, ha₃]
    ring
  simpa [hterm, C] using h

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.norm_powerDifference_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.norm_powerDifference_le
