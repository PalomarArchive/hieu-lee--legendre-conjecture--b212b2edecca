module

public import LegendreConjecture.ZetaTrapAnalytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! The integral of a simple pole inside the trap rectangle. -/

@[expose] public section

namespace ZetaPrimeTrap

open Complex Set

private theorem integral_log_edge {X : ℝ → ℂ} {s t : ℝ} {d : ℂ}
    (hX : ∀ v, HasDerivAt X d v) (hslit : ∀ v ∈ uIcc s t, X v ∈ slitPlane) :
    (∫ v : ℝ in s..t, d * (X v)⁻¹) = log (X t) - log (X s) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ log (X v))
  · intro v hv
    simpa only [div_eq_mul_inv] using (hX v).clog_real (hslit v hv)
  · apply ContinuousOn.intervalIntegrable
    intro v hv
    have hinv := (hX v).continuousAt.inv₀ (slitPlane_ne_zero (hslit v hv))
    exact (hinv.const_mul d).continuousWithinAt

/-- A simple interior pole contributes `2πi` to the counterclockwise trap integral. -/
theorem trapContourIntegral_pole {a b w r t : ℝ} (hr : r ∈ Ioo 0 w) (ht : t ∈ Ioo a b) :
    trapContourIntegral a b w (fun z ↦ (z - atHeight r t)⁻¹) = 2 * (Real.pi : ℂ) * I := by
  let p := atHeight r t
  have horizontal (y u : ℝ) : HasDerivAt (fun v : ℝ ↦ atHeight v y) (1 : ℂ) u := by
    simpa [atHeight] using
      (((hasDerivAt_id' u).const_add (1 / 2 : ℝ)).ofReal_comp.add_const ((y : ℂ) * I))
  have vertical (u y : ℝ) : HasDerivAt (fun v : ℝ ↦ atHeight u v) I y := by
    simpa [atHeight] using
      ((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add ((1 / 2 + u : ℝ) : ℂ)
  have hor (y : ℝ) (hy : y ≠ t) :
      (∫ u : ℝ in 0..w, (atHeight u y - p)⁻¹) =
        log (atHeight w y - p) - log (atHeight 0 y - p) := by
    simpa only [one_mul] using integral_log_edge (s := 0) (t := w)
      (fun u ↦ (horizontal y u).sub_const p) (fun u _ ↦
        mem_slitPlane_iff.mpr (Or.inr (by simpa [p] using sub_ne_zero.mpr hy)))
  have right : (∫ y : ℝ in a..b, I * (atHeight w y - p)⁻¹) =
      log (atHeight w b - p) - log (atHeight w a - p) := by
    have hre := sub_pos.mpr (add_lt_add_right hr.2 (1 / 2))
    exact integral_log_edge (fun y ↦ (vertical w y).sub_const p) (fun _ _ ↦
      mem_slitPlane_iff.mpr (Or.inl (by simpa only [p, sub_re, atHeight_re] using hre)))
  have left : (∫ y : ℝ in a..b, I * (atHeight 0 y - p)⁻¹) =
      log (p - atHeight 0 b) - log (p - atHeight 0 a) := by
    have h := integral_log_edge (s := a) (t := b)
      (fun y ↦ ((vertical 0 y).sub_const p).neg) (fun _ _ ↦
        mem_slitPlane_iff.mpr (Or.inl (by
          simpa only [p, Pi.neg_apply, neg_re, sub_re, atHeight_re, add_zero, neg_sub,
            add_sub_cancel_left]
            using hr.1)))
    simp only [Pi.neg_apply, inv_neg, neg_mul_neg] at h
    simpa only [neg_sub] using h
  have ha : (atHeight 0 a - p).im < 0 := by simpa [p] using sub_neg.mpr ht.1
  have hb : 0 < (atHeight 0 b - p).im := by simpa [p] using sub_pos.mpr ht.2
  have bottom : log (p - atHeight 0 a) = log (atHeight 0 a - p) + (Real.pi : ℂ) * I := by
    rw [← neg_sub (atHeight 0 a) p]
    apply Complex.ext
    · rw [log_re, norm_neg]
      simp [log_re, mul_re]
    · rw [log_im, arg_neg_eq_arg_add_pi_of_im_neg ha]
      simp [log_im, mul_im]
  have top : log (p - atHeight 0 b) = log (atHeight 0 b - p) - (Real.pi : ℂ) * I := by
    rw [← neg_sub (atHeight 0 b) p]
    apply Complex.ext
    · rw [log_re, norm_neg]
      simp [log_re, mul_re]
    · rw [log_im, arg_neg_eq_arg_sub_pi_of_im_pos hb]
      simp [log_im, mul_im]
  rw [trapContourIntegral, hor a ht.1.ne, hor b ht.2.ne.symm, right, left, bottom, top]
  ring

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.trapContourIntegral_pole' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.trapContourIntegral_pole
