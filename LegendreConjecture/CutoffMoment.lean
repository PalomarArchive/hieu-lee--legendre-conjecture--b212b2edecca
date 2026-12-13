module

public import LegendreConjecture.MovingWindowCriterion

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cutoff zero-signal moment bound from the interior prime mass and exterior sine energy. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real Finset MeasureTheory intervalIntegral

/-- Interior mass, exterior sine energy, and an explicit formula bound the cutoff moment. -/
theorem cutoff_moment_le {n : ℕ} {η : ℝ → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hη : ∀ x, 0 ≤ η x)
    (hinner : (∑ m ∈ (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ 1),
      primeWeight η n m) ≤ 2 * B)
    (henergy : (∫ t in (1 / 2 : ℝ)..2 * Real.pi,
      (∑ m ∈ exteriorPrimeTerms n,
        primeWeight η n m * Real.sin (t * logOffset n m) / logOffset n m) ^ 2) ≤ 2000 * B ^ 2)
    (hexplicit : ∀ t ∈ window, |1 - primeSignal η n t - 2 * zeroSignal n t| ≤ 1) :
    (∫ t in window, zeroSignal n t ^ 2) ≤ 10000 * B ^ 2 := by
  let S := exteriorPrimeTerms n
  let b := primeWeight η n
  let u := logOffset n
  let I (t : ℝ) := ∑ m ∈ (primeTerms n).filter (fun m ↦ |u m| ≤ 1), b m * kernel (u m) t
  let F (t : ℝ) := ∑ m ∈ S, b m * sin (t * u m) / u m
  have hkernel (v t : ℝ) (ht : t ∈ window) : |kernel v t| ≤ 2 := by
    have hlo : 1 / 2 < t := ht.1
    have hdiv : 0 ≤ t / π := div_nonneg (by linarith) pi_pos.le
    rw [kernel, abs_mul, abs_of_nonneg hdiv]
    calc
      _ ≤ (t / π) * 1 := mul_le_mul_of_nonneg_left (abs_sinc_le_one _) hdiv
      _ ≤ 2 := by
        rw [mul_one, div_le_iff₀ pi_pos]
        exact ht.2
  have hI (t : ℝ) (ht : t ∈ window) : |I t| ≤ 4 * B := by
    let Sinner := (primeTerms n).filter (fun m ↦ |u m| ≤ 1)
    calc
      |I t| ≤ ∑ m ∈ Sinner, |b m * kernel (u m) t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Sinner, b m * 2 := by
        apply Finset.sum_le_sum
        intro m _
        have hb : 0 ≤ b m :=
          div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hη _)) (sqrt_nonneg _)
        rw [abs_mul, abs_of_nonneg hb]
        exact mul_le_mul_of_nonneg_left (hkernel (u m) t ht) hb
      _ = (∑ m ∈ Sinner, b m) * 2 := Finset.sum_mul .. |>.symm
      _ ≤ 4 * B := by
        change (∑ m ∈ Sinner, b m) ≤ 2 * B at hinner
        linarith only [hinner]
  have hbound (t : ℝ) (ht : t ∈ window) :
      zeroSignal n t ^ 2 ≤ 18 * B ^ 2 + (1 / 2) * F t ^ 2 := by
    let E := 1 - primeSignal η n t - 2 * zeroSignal n t
    have hE : |E| ≤ 1 := hexplicit t ht
    have hdecomp : 2 * zeroSignal n t = 1 - I t - F t / π - E := by
      dsimp only [E]
      rw [primeSignal_split]
      change 2 * zeroSignal n t = 1 - I t - F t / π - (1 - (I t + F t / π) - 2 * zeroSignal n t)
      ring
    have hFabs : |F t / π| ≤ |F t| := by
      rw [abs_div, abs_of_pos pi_pos]
      exact div_le_self (abs_nonneg _) (by linarith [pi_gt_three])
    have hZabs : |2 * zeroSignal n t| ≤ 6 * B + |F t| := by
      rw [hdecomp]
      have hfirst : |1 - I t| ≤ 1 + |I t| := by simpa only [abs_one] using abs_sub (1 : ℝ) (I t)
      linarith only [abs_sub (1 - I t - F t / π) E, abs_sub (1 - I t) (F t / π), hfirst,
        hI t ht, hFabs, hE, hB]
    calc
      zeroSignal n t ^ 2 = |2 * zeroSignal n t| ^ 2 / 4 := by rw [sq_abs]; ring
      _ ≤ (6 * B + |F t|) ^ 2 / 4 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hZabs _) (by norm_num)
      _ ≤ 18 * B ^ 2 + (1 / 2) * F t ^ 2 := by
        rw [← sq_abs (F t)]
        nlinarith only [sq_nonneg (6 * B - |F t|)]
  have hends : (1 / 2 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hconstant : IntervalIntegrable (fun _ : ℝ ↦ 18 * B ^ 2) volume (1 / 2) (2 * π) :=
    continuous_const.intervalIntegrable _ _
  have hscaled : IntervalIntegrable (fun t ↦ (1 / 2) * F t ^ 2) volume (1 / 2) (2 * π) :=
    ((hF.pow 2).const_mul _).intervalIntegrable _ _
  have hwindow : MeasurableSet window := measurableSet_Ioc
  have hZ : IntegrableOn (fun t ↦ zeroSignal n t ^ 2) window := by
    have hmeas : Measurable (zeroSignal n) := measurable_zeroSignalThrough n (2 * π)
    refine ((hconstant.add hscaled).1).mono' (hmeas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hwindow] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound t ht
  calc
    _ ≤ ∫ t in window, 18 * B ^ 2 + (1 / 2) * F t ^ 2 :=
      setIntegral_mono_on hZ (hconstant.add hscaled).1 hwindow hbound
    _ = (2 * π - 1 / 2) * (18 * B ^ 2) + (1 / 2) * (∫ t in (1 / 2 : ℝ)..2 * π, F t ^ 2) := by
      change (∫ t in Set.Ioc (1 / 2 : ℝ) (2 * π), 18 * B ^ 2 + (1 / 2) * F t ^ 2) = _
      rw [← intervalIntegral.integral_of_le hends, integral_add hconstant hscaled,
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    _ ≤ 10000 * B ^ 2 := by
      have hlength : 2 * π - 1 / 2 ≤ 8 := by linarith [pi_le_four]
      have hCbound := mul_le_mul_of_nonneg_right hlength (show 0 ≤ 18 * B ^ 2 by positivity)
      change (∫ t in (1 / 2 : ℝ)..2 * π, F t ^ 2) ≤ 2000 * B ^ 2 at henergy
      nlinarith only [hCbound, henergy, sq_nonneg B]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cutoff_moment_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cutoff_moment_le
