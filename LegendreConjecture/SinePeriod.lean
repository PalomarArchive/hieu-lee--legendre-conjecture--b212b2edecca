module

public import LegendreConjecture.SineProbe

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Poisson summation for the sine probe and the resulting finite strip bound. -/

public section
noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real MeasureTheory Set Filter Asymptotics intervalIntegral
open scoped FourierTransform

private def probeWindow (β u t : ℝ) : ℂ :=
  (sin (β * max 0 (1 - |t|)) : ℂ) * Complex.exp ((↑(-β * t * u) : ℂ) * Complex.I)

private theorem continuous_probeWindow (β u : ℝ) : Continuous (probeWindow β u) := by
  unfold probeWindow
  fun_prop

private theorem probeWindow_eq_zero {β u t : ℝ} (ht : 1 ≤ |t|) :
    probeWindow β u t = 0 := by
  simp [probeWindow, max_eq_left (sub_nonpos.mpr ht)]

private theorem probeWindow_integral {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    (∫ t, probeWindow β u t) = (↑(probePeriod β * probeKernel β u) : ℂ) := by
  let positive (t : ℝ) : ℂ :=
    (sin (β - β * t) : ℂ) * Complex.exp ((↑(-(β * t * u)) : ℂ) * Complex.I)
  let negative (t : ℝ) : ℂ :=
    (sin (β - β * t) : ℂ) * Complex.exp ((↑(β * t * u) : ℂ) * Complex.I)
  have hpos : (∫ t in (0 : ℝ)..1, probeWindow β u t) = ∫ t in (0 : ℝ)..1, positive t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp only [probeWindow, positive, abs_of_nonneg ht.1, max_eq_right (sub_nonneg.mpr ht.2)]
    ring_nf
  have hneg : (∫ t in (-1 : ℝ)..0, probeWindow β u t) = ∫ t in (0 : ℝ)..1, negative t := by
    rw [← show (∫ t in (0 : ℝ)..1, probeWindow β u (-t)) =
        ∫ t in (-1 : ℝ)..0, probeWindow β u t by simp [integral_comp_neg]]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp only [probeWindow, negative, abs_neg, abs_of_nonneg ht.1,
      max_eq_right (sub_nonneg.mpr ht.2)]
    ring_nf
  have hscale :=
    integral_comp_mul_left (fun y : ℝ ↦ sin (β - y) * cos (y * u))
      (a := 0) (b := 1) hβ.ne'
  calc
    (∫ t, probeWindow β u t) = ∫ t in (-1 : ℝ)..1, probeWindow β u t := by
      rw [integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      congr 1
      refine (indicator_eq_self.2 ?_).symm
      intro t ht
      exact abs_le.mp (le_of_lt (lt_of_not_ge fun h ↦ ht (probeWindow_eq_zero h)))
    _ = (∫ t in (0 : ℝ)..1, negative t) + ∫ t in (0 : ℝ)..1, positive t := by
      rw [← hneg, ← hpos, integral_add_adjacent_intervals
        ((continuous_probeWindow β u).intervalIntegrable _ _)
        ((continuous_probeWindow β u).intervalIntegrable _ _)]
    _ = ∫ t in (0 : ℝ)..1, (↑(2 * (sin (β - β * t) * cos (β * t * u))) : ℂ) := by
      rw [← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by dsimp [negative]; fun_prop) _ _)
        (Continuous.intervalIntegrable (by dsimp [positive]; fun_prop) _ _)]
      congr 1 with t
      dsimp only [negative, positive]
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp only [cos_neg, sin_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    _ = (↑(probePeriod β * probeKernel β u) : ℂ) := by
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
      simp only [mul_zero, mul_one, smul_eq_mul] at hscale
      rw [hscale, probePeriod, probeKernel]
      apply Complex.ofReal_inj.mpr
      generalize (∫ t in (0 : ℝ)..β, sin (β - t) * cos (t * u)) = integral
      field_simp [hβ.ne', pi_ne_zero]

private theorem fourier_probeWindow {β : ℝ} (hβ : 0 < β) (x : ℝ) (k : ℤ) :
    𝓕 (probeWindow β x) (k : ℝ) = (↑(probePeriod β * probeKernel β
      (x + k * probePeriod β)) : ℂ) := by
  have hmod (t : ℝ) : -2 * π * t * k + -β * t * x =
      -β * t * (x + k * probePeriod β) := by
    rw [probePeriod]
    field_simp [hβ.ne']
    ring
  rw [← probeWindow_integral hβ, fourier_real_eq_integral_exp_smul]
  congr 1 with t
  simp only [probeWindow, smul_eq_mul]
  rw [mul_left_comm (Complex.exp _) _, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hmod]

private theorem summable_probeKernel {β : ℝ} (hβ : 0 < β) (hu : β < π) (x : ℝ) :
    Summable fun k : ℤ ↦ probeKernel β (x + k * probePeriod β) := by
  have hp := two_lt_probePeriod hβ hu
  have hlarge : ∀ᶠ k : ℤ in cofinite, |x| + 2 ≤ |(k : ℝ)| := by
    have h := Int.tendsto_coe_cofinite.eventually
      (isCompact_Icc (a := -(|x| + 2)) (b := |x| + 2)).compl_mem_cocompact
    exact h.mono (fun k hk ↦ (not_le.mp fun h ↦ hk (abs_le.mp h)).le)
  have hcomparison : Summable fun k : ℤ ↦ 2 / |(k : ℝ)| ^ (2 : ℕ) := by
    simpa only [sq_abs, mul_one_div] using
      (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left (2 : ℝ)
  refine .of_norm_bounded_eventually hcomparison ?_
  filter_upwards [hlarge] with k hk
  have htriangle : |(k : ℝ) * probePeriod β| ≤ |x + k * probePeriod β| + |x| := by
    simpa only [add_neg_cancel_comm, abs_neg] using abs_add_le (x + k * probePeriod β) (-x)
  have hp0 : 0 < probePeriod β := by linarith only [hp]
  rw [abs_mul, abs_of_pos hp0] at htriangle
  have hmul := mul_le_mul_of_nonneg_left hp.le (abs_nonneg (k : ℝ))
  have hle : |(k : ℝ)| ≤ |x + k * probePeriod β| := by linarith only [hmul, htriangle, hk]
  have htwo : 2 ≤ |x + k * probePeriod β| := by linarith only [abs_nonneg x, hle, hk]
  have hkpos : 0 < |(k : ℝ)| := by linarith only [abs_nonneg x, hk]
  rw [Real.norm_eq_abs]
  exact (probeKernel_tail hβ hu htwo).trans (div_le_div_of_nonneg_left (by norm_num)
    (pow_pos hkpos _) (pow_le_pow_left₀ (abs_nonneg _) hle 2))

/-- The translates of the sine probe across the full period lattice have a constant sum. -/
theorem probeKernel_period {β : ℝ} (hβ : 0 < β) (hu : β < π) (x : ℝ) :
    HasSum (fun k : ℤ ↦ probeKernel β (x + k * probePeriod β)) (sin β / probePeriod β) := by
  have hP : probePeriod β ≠ 0 := by linarith only [two_lt_probePeriod hβ hu]
  have hf : Summable fun k : ℤ ↦ 𝓕 (probeWindow β x) (k : ℝ) := by
    simp_rw [fourier_probeWindow hβ]
    exact Complex.summable_ofReal.mpr ((summable_probeKernel hβ hu x).mul_left _)
  have hdecay : (probeWindow β x) =O[cocompact ℝ] fun t : ℝ ↦ |t| ^ (-(2 : ℝ)) := by
    refine (isBigOWith_iff.mpr ?_ : IsBigOWith 0 (cocompact ℝ) _ _).isBigO
    filter_upwards [(isCompact_Icc (a := (-1 : ℝ)) (b := 1)).compl_mem_cocompact]
      with t ht
    have ht' : 1 ≤ |t| := (not_le.mp fun h ↦ ht (abs_le.mp h)).le
    simp [probeWindow_eq_zero (β := β) (u := x) ht']
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (continuous_probeWindow β x) (show (1 : ℝ) < 2 by norm_num) hdecay hf 0
  have htime : (∑' k : ℤ, probeWindow β x (k : ℝ)) = (↑(sin β) : ℂ) := by
    rw [tsum_eq_single 0]
    · simp [probeWindow]
    · intro k hk
      apply probeWindow_eq_zero
      exact_mod_cast Int.one_le_abs hk
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one,
    htime] at hpoisson
  have hsum : HasSum (fun k : ℤ ↦ 𝓕 (probeWindow β x) (k : ℝ)) (↑(sin β) : ℂ) := by
    rw [hpoisson]
    exact hf.hasSum
  simp_rw [fourier_probeWindow hβ] at hsum
  have hreal := Complex.hasSum_ofReal.mp hsum
  apply (hasSum_mul_left_iff hP).mp
  rwa [mul_div_cancel₀ _ hP]

/-- Any finite set of translates on the strip is bounded by the full period sum. -/
theorem probeKernel_period_bound {β : ℝ} (hβ : 0 < β) (hu : β < π) {x : ℝ}
    (hx : x ∈ Icc 1 (probePeriod β - 1)) (s : Finset ℤ) :
    (∑ k ∈ s, probeKernel β (x + k * probePeriod β)) ≤ sin β / probePeriod β := by
  have h := probeKernel_period hβ hu x
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum s (fun k _ ↦ probeKernel_strip hβ hu hx k)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_period' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_period

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_period_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_period_bound
