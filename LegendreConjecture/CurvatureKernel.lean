module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The sinc-squared cardinal kernel on the unit grid. -/

public section
noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real MeasureTheory intervalIntegral

@[expose] def cardinalKernel (x : ℝ) : ℝ := sinc (π * x) ^ 2

/-- The cosine transform of the triangle window is the cardinal kernel. -/
theorem cardinalKernel_triangle (x : ℝ) :
    (∫ t in (0 : ℝ)..1, 2 * (1 - t) * cos (2 * π * x * t)) = cardinalKernel x := by
  by_cases hx : x = 0
  · subst x
    simp only [mul_zero, zero_mul, cos_zero, mul_one, cardinalKernel, sinc_zero, one_pow]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (g := fun t : ℝ ↦ t) (continuous_const.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    norm_num [smul_eq_mul]
  let a := 2 * π * x
  have hd (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ 2 * ((1 - u) * (a * sin (a * u)) - cos (a * u)))
        (a ^ 2 * (2 * (1 - t) * cos (a * t))) t := by
    have hl : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      change HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - id) (-1) t
      simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hr : HasDerivAt (fun u : ℝ ↦ a * u) a t := by
      simpa only [id, mul_one] using (hasDerivAt_id t).const_mul a
    have hs := (hasDerivAt_sin (a * t)).comp t hr
    have hc := (hasDerivAt_cos (a * t)).comp t hr
    convert (((hl.mul (hs.const_mul a)).sub hc).const_mul 2) using 1
    · rfl
    · simp only [Function.comp_apply]
      ring
  have hi := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hd t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [mul_one, mul_zero, sub_self, zero_mul, zero_sub,
    cos_zero, sin_zero] at hi
  have hp : π * x ≠ 0 := mul_ne_zero pi_ne_zero hx
  rw [cardinalKernel, sinc_of_ne_zero hp]
  change (∫ t in (0 : ℝ)..1, 2 * (1 - t) * cos (a * t)) = _
  apply (mul_right_inj' (show a ^ 2 ≠ 0 from pow_ne_zero _ (mul_ne_zero two_pi_pos.ne' hx))).1
  rw [← intervalIntegral.integral_const_mul, hi]
  dsimp only [a]
  rw [mul_assoc 2 π x, cos_two_mul_eq_one_sub]
  field_simp [pi_ne_zero, hx]
  ring

theorem cardinalKernel_nonneg (x : ℝ) : 0 ≤ cardinalKernel x := sq_nonneg _

theorem cardinalKernel_int (j k : ℤ) :
    cardinalKernel ((j : ℝ) - k) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst k
    simp [cardinalKernel]
  have hsub : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  rw [ite_eq_right h, cardinalKernel, sinc_of_ne_zero (mul_ne_zero pi_ne_zero hsub),
    mul_comm π, ← Int.cast_sub, sin_int_mul_pi]
  simp

theorem cardinalKernel_tail {x : ℝ} (hx : x ≠ 0) : cardinalKernel x ≤ 1 / x ^ 2 := by
  rw [cardinalKernel, sinc_of_ne_zero (mul_ne_zero pi_ne_zero hx), div_pow]
  refine (div_le_div_of_nonneg_right (sin_sq_le_one _) (sq_nonneg _)).trans ?_
  refine one_div_le_one_div_of_le (sq_pos_of_ne_zero hx) ?_
  have hπ : 1 ≤ π ^ 2 :=
    one_le_pow₀ (show 1 ≤ π by linarith only [pi_gt_three])
  simpa only [mul_pow, one_mul] using mul_le_mul_of_nonneg_right hπ (sq_nonneg x)

open Set Filter Asymptotics
open scoped FourierTransform

private def cardinalWindow (x t : ℝ) : ℂ :=
  (max 0 (1 - |t|) : ℝ) * Complex.exp ((↑(2 * π * x * t) : ℂ) * Complex.I)

private theorem continuous_cardinalWindow (x : ℝ) : Continuous (cardinalWindow x) := by
  unfold cardinalWindow
  fun_prop

private theorem cardinalWindow_eq_zero {x t : ℝ} (ht : 1 ≤ |t|) :
    cardinalWindow x t = 0 := by
  simp [cardinalWindow, max_eq_left (sub_nonpos.mpr ht)]

private theorem integral_cardinalWindow (x : ℝ) :
    (∫ t, cardinalWindow x t) = (cardinalKernel x : ℂ) := by
  have hc := continuous_cardinalWindow x
  calc
    (∫ t, cardinalWindow x t) = ∫ t in (-1 : ℝ)..1, cardinalWindow x t := by
      rw [integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      congr 1
      refine (indicator_eq_self.2 ?_).symm
      intro t ht
      exact abs_le.mp (le_of_lt (lt_of_not_ge fun h ↦ ht (cardinalWindow_eq_zero h)))
    _ = ∫ t in (0 : ℝ)..1, (cardinalWindow x (-t) + cardinalWindow x t) := by
      rw [← integral_add_adjacent_intervals (b := (0 : ℝ))
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_add (f := fun t : ℝ ↦ cardinalWindow x (-t))
          ((hc.comp continuous_neg).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        integral_comp_neg, neg_zero]
    _ = (cardinalKernel x : ℂ) := by
      rw [← cardinalKernel_triangle, ← intervalIntegral.integral_ofReal]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      simp only [cardinalWindow, abs_neg, abs_of_nonneg ht.1, max_eq_right (sub_nonneg.mpr ht.2)]
      rw [mul_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp only [cos_neg, sin_neg, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring

private theorem fourier_cardinalWindow (x y : ℝ) :
    𝓕 (cardinalWindow x) y = (cardinalKernel (x - y) : ℂ) := by
  rw [← integral_cardinalWindow, fourier_real_eq_integral_exp_smul]
  congr 1 with t
  simp only [cardinalWindow, smul_eq_mul]
  rw [mul_left_comm (Complex.exp _) _, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  rw [show -2 * π * t * y + 2 * π * x * t = 2 * π * (x - y) * t by ring]

private theorem summable_cardinalKernel (x : ℝ) :
    Summable (fun k : ℤ ↦ cardinalKernel (x - k)) := by
  have hlarge : ∀ᶠ k : ℤ in cofinite, 2 * |x| + 1 ≤ |(k : ℝ)| := by
    filter_upwards [Int.tendsto_coe_cofinite.eventually
      (isCompact_Icc (a := -(2 * |x| + 1)) (b := 2 * |x| + 1)).compl_mem_cocompact]
      with k hk
    exact le_of_not_ge fun h ↦ hk (abs_le.mp h)
  have hcomp : Summable (fun k : ℤ ↦ 4 / (k : ℝ) ^ 2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left (4 : ℝ)
  refine .of_norm_bounded_eventually hcomp ?_
  filter_upwards [hlarge] with k hk
  have hkpos : 0 < |(k : ℝ)| := by linarith only [hk, abs_nonneg x]
  have hhalf : |(k : ℝ)| / 2 ≤ |x - k| := by
    have htriangle := abs_sub_abs_le_abs_sub (k : ℝ) x
    rw [abs_sub_comm (k : ℝ) x] at htriangle
    linarith only [hk, htriangle]
  have hxk : x - (k : ℝ) ≠ 0 := abs_pos.mp ((half_pos hkpos).trans_le hhalf)
  rw [Real.norm_of_nonneg (cardinalKernel_nonneg _), ← sq_abs (k : ℝ)]
  refine (cardinalKernel_tail hxk).trans ?_
  rw [div_le_div_iff₀ (sq_pos_of_ne_zero hxk) (pow_pos hkpos _)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |(k : ℝ)| / 2) hhalf 2
  rw [sq_abs] at hsq
  nlinarith only [hsq]

/-- The integer translates of the cardinal kernel form a partition of unity. -/
theorem cardinalKernel_sum (x : ℝ) :
    HasSum (fun k : ℤ ↦ cardinalKernel (x - k)) 1 := by
  have hsum : Summable (fun k : ℤ ↦ 𝓕 (cardinalWindow x) (k : ℝ)) := by
    simp_rw [fourier_cardinalWindow]
    exact Complex.summable_ofReal.mpr (summable_cardinalKernel x)
  have hdecay : cardinalWindow x =O[cocompact ℝ] fun t : ℝ ↦ |t| ^ (-(2 : ℝ)) := by
    refine (isBigOWith_iff.mpr ?_ : IsBigOWith 0 (cocompact ℝ) _ _).isBigO
    filter_upwards [(isCompact_Icc (a := (-1 : ℝ)) (b := 1)).compl_mem_cocompact]
      with t ht
    have ht' : 1 ≤ |t| := le_of_not_ge fun h ↦ ht (abs_le.mp h)
    simp [cardinalWindow_eq_zero (x := x) ht']
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (continuous_cardinalWindow x) (show (1 : ℝ) < 2 by norm_num) hdecay hsum 0
  have htime : (∑' k : ℤ, cardinalWindow x (k : ℝ)) = 1 := by
    rw [tsum_eq_single 0]
    · simp [cardinalWindow]
    · intro k hk
      apply cardinalWindow_eq_zero
      exact_mod_cast Int.one_le_abs hk
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, htime] at hpoisson
  have htotal : HasSum (fun k : ℤ ↦ 𝓕 (cardinalWindow x) (k : ℝ)) (↑(1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one, hpoisson]
    exact hsum.hasSum
  simp_rw [fourier_cardinalWindow] at htotal
  exact Complex.hasSum_ofReal.mp htotal

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cardinalKernel_triangle' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cardinalKernel_triangle

/-- info: 'LegendreConjecture.OneSidedZeros.cardinalKernel_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cardinalKernel_sum
