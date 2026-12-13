module

public import LegendreConjecture.PairedZero
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The translated log test on the line of absolute convergence. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real MeasureTheory
open scoped ContDiff

def squareTest (η : ℝ → ℝ) (n : ℕ) (t y : ℝ) : ℝ :=
  η (y - log (squareCenter n)) * kernel (height n * (y - log (squareCenter n))) t

theorem squareTest_smooth {η : ℝ → ℝ} (hη : SmoothBump η) (n : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (squareTest η n t) := by
  have h : ContDiff ℝ ∞ sinc := by
    have hd : DifferentiableOn ℂ (dslope Complex.sin 0) Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_sin.differentiableOn
    have hcd : ContDiff ℂ ∞ (dslope Complex.sin 0) :=
      (hd.analyticOnNhd isOpen_univ).contDiff
    have he : sinc = Complex.reCLM ∘ dslope Complex.sin 0 ∘ Complex.ofRealCLM := by
      funext x
      rcases eq_or_ne x 0 with rfl | hx
      · simp [dslope_same]
      · simp [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hx), slope_def_field,
          ← Complex.ofReal_sin, ← Complex.ofReal_div, sinc_of_ne_zero hx]
    rw [he]
    exact Complex.reCLM.contDiff.comp
      ((hcd.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
  have he := hη.smooth
  unfold squareTest kernel
  fun_prop

theorem squareTest_zero {η : ℝ → ℝ} (hη : SmoothBump η) {n : ℕ} {t y : ℝ}
    (hy : 1 ≤ |y - log (squareCenter n)|) : squareTest η n t y = 0 := by
  rw [squareTest, hη.support _ hy, zero_mul]

theorem squareTest_compact {η : ℝ → ℝ} (hη : SmoothBump η) (n : ℕ) (t : ℝ) :
    HasCompactSupport (squareTest η n t) := by
  let L := log (squareCenter n)
  apply HasCompactSupport.intro (isCompact_Icc (a := L - 1) (b := L + 1))
  intro y hy
  apply squareTest_zero hη
  exact le_of_not_gt fun h ↦ hy (by unfold L; constructor <;> linarith [(abs_lt.mp h).1,
    (abs_lt.mp h).2])

theorem squareTest_positive_axis {η : ℝ → ℝ} (hη : SmoothBump η)
    {n : ℕ} (hn : 4 ≤ n) (t : ℝ) (y : ℝ) (hy : y ≤ 0) : squareTest η n t y = 0 := by
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : 3 < squareCenter n := by unfold squareCenter; linarith [sq_nonneg (n : ℝ)]
  have hl := (lt_log_iff_exp_lt (by linarith : 0 < squareCenter n)).mpr
    (exp_one_lt_three.trans hc)
  exact squareTest_zero hη (le_trans (by linarith : 1 ≤ -(y - log (squareCenter n)))
    (neg_le_abs _))

theorem squareTest_prime_sum {η : ℝ → ℝ} (hη : SmoothBump η) (n : ℕ) (t : ℝ) :
    (∑' m : ℕ, ArithmeticFunction.vonMangoldt m / sqrt m * squareTest η n t (log m)) =
      primeSignal η n t := by
  rw [tsum_eq_sum (s := primeTerms n), primeSignal]
  · apply Finset.sum_congr rfl
    intro m _
    unfold squareTest primeWeight logOffset
    ring
  · intro m hm
    by_cases hm0 : m = 0
    · simp [hm0]
    have hu : ⌈exp (log (squareCenter n) + 1)⌉₊ < m :=
      lt_of_not_ge fun h ↦ hm (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, h⟩)
    have hu' := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hu)
    have hl := (lt_log_iff_exp_lt (by positivity : 0 < (m : ℝ))).mpr hu'
    rw [squareTest_zero hη
      (le_trans (by linarith : 1 ≤ log m - log (squareCenter n)) (le_abs_self _)), mul_zero]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.squareTest_prime_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.squareTest_prime_sum
