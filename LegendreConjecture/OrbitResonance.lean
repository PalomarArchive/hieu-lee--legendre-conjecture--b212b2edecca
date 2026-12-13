module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Averaging a finite Fourier sum isolates the pairs with zero shifted frequency. -/

@[expose] public section

namespace LegendreConjecture.OrbitResonance

open Finset
open scoped ComplexConjugate Interval

variable {ι : Type*} [Fintype ι]

/-- The complex Fourier phase of frequency `u` at time `t`. -/
noncomputable def phase (u t : ℝ) : ℂ := Complex.exp (Complex.I * (↑(u * t) : ℂ))

/-- The orbit sum with frequencies `v` and coefficients `c`. -/
noncomputable def orbitSum (v : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ j, c j * phase (v j) t

/-- The nonnegative squared amplitude of the orbit sum. -/
noncomputable def weight (v : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℝ := ‖orbitSum v c t‖ ^ 2

private theorem continuous_phase (u : ℝ) : Continuous (phase u) := by
  unfold phase
  fun_prop

private theorem weight_mul_phase (v : ι → ℝ) (c : ι → ℂ) (b t : ℝ) :
    (weight v c t : ℂ) * phase b t =
      ∑ j, ∑ k, (c j * conj (c k)) * phase (v j - v k + b) t := by
  rw [weight, Complex.ofReal_pow, ← Complex.mul_conj', orbitSum, map_sum, sum_mul, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro k _
  unfold phase
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  calc
    _ = (c j * conj (c k)) *
        (Complex.exp (Complex.I * ↑(v j * t)) * Complex.exp (-Complex.I * ↑(v k * t)) *
          Complex.exp (Complex.I * ↑(b * t))) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring

private noncomputable def phaseAverage (a H u : ℝ) : ℂ :=
  (∫ t in a..a + H, phase u t) / (H : ℂ)

private theorem phaseAverage_zero (a H : ℝ) (hH : 0 < H) : phaseAverage a H 0 = 1 := by
  have hH' : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  simp [phaseAverage, phase, hH']

private theorem norm_phaseAverage_le (a H δ u : ℝ) (hH : 0 < H) (hδ : 0 < δ)
    (hu : δ ≤ |u|) : ‖phaseAverage a H u‖ ≤ 2 / (H * δ) := by
  have hu' : u ≠ 0 := by
    intro h
    rw [h, abs_zero] at hu
    exact hδ.not_ge hu
  have hIu : Complex.I * (u : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hu')
  have hphase (t : ℝ) : phase u t = Complex.exp ((Complex.I * (u : ℂ)) * t) := by
    simp [phase, mul_assoc]
  have hnorm (t : ℝ) : ‖phase u t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hIntegral : (∫ t in a..a + H, phase u t) =
      (phase u (a + H) - phase u a) / (Complex.I * (u : ℂ)) := by
    simp only [hphase, integral_exp_mul_complex hIu]
  have hnum : ‖phase u (a + H) - phase u a‖ ≤ 2 := by
    simpa only [hnorm, one_add_one_eq_two] using norm_sub_le (phase u (a + H)) (phase u a)
  rw [phaseAverage, hIntegral, norm_div, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hH,
    div_div, mul_comm |u| H]
  exact div_le_div₀ zero_le_two hnum (mul_pos hH hδ) (mul_le_mul_of_nonneg_left hu hH.le)

/-- The normalized shifted weight integral is within `2 / (H * δ)` times the squared
coefficient mass of the sum over all resonant pairs. This includes distinct indices whose
shifted frequency difference vanishes. -/
theorem norm_shifted_weight_average_sub_resonance_le (v : ι → ℝ) (c : ι → ℂ)
    (a H b δ : ℝ) (hH : 0 < H) (hδ : 0 < δ)
    (hgap : ∀ j k, v j - v k + b ≠ 0 → δ ≤ |v j - v k + b|) :
    ‖(∫ t in a..a + H, (weight v c t : ℂ) * phase b t) / (H : ℂ) -
      (∑ j, ∑ k, if v j - v k + b = 0 then c j * conj (c k) else 0)‖ ≤
      (2 / (H * δ)) * (∑ j, ‖c j‖) ^ 2 := by
  let f (j k : ι) (t : ℝ) := (c j * conj (c k)) * phase (v j - v k + b) t
  have hcont (j k : ι) : Continuous (f j k) := continuous_const.mul (continuous_phase _)
  have hIntegral : (∫ t in a..a + H, (weight v c t : ℂ) * phase b t) =
      ∑ j, ∑ k, ∫ t in a..a + H, f j k t := by
    simp only [weight_mul_phase]
    change (∫ t in a..a + H, ∑ j, ∑ k, f j k t) = _
    rw [intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl fun j _ ↦
        intervalIntegral.integral_finsetSum fun k _ ↦ (hcont j k).intervalIntegrable _ _
    · intro j _
      exact (continuous_finsetSum _ fun k _ ↦ hcont j k).intervalIntegrable _ _
  have havg : (∫ t in a..a + H, (weight v c t : ℂ) * phase b t) / (H : ℂ) =
      ∑ j, ∑ k, (c j * conj (c k)) * phaseAverage a H (v j - v k + b) := by
    rw [hIntegral]
    simp only [sum_div, f, intervalIntegral.integral_const_mul, phaseAverage, mul_div_assoc]
  let E (j k : ι) : ℂ := (c j * conj (c k)) * phaseAverage a H (v j - v k + b) -
    (if v j - v k + b = 0 then c j * conj (c k) else 0)
  rw [havg, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  change ‖∑ j, ∑ k, E j k‖ ≤ _
  calc
    _ ≤ ∑ j, ‖∑ k, E j k‖ := norm_sum_le _ _
    _ ≤ ∑ j, ∑ k, ‖E j k‖ := sum_le_sum fun j _ ↦ norm_sum_le _ _
    _ ≤ ∑ j, ∑ k, (2 / (H * δ)) * (‖c j‖ * ‖c k‖) := by
      refine sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦ ?_
      by_cases h : v j - v k + b = 0
      · have hE : E j k = 0 := by simp [E, h, phaseAverage_zero a H hH]
        rw [hE, norm_zero]
        positivity
      · simp only [E, ite_eq_right h, sub_zero, norm_mul, Complex.norm_conj]
        rw [mul_comm (2 / (H * δ))]
        exact mul_le_mul_of_nonneg_left (norm_phaseAverage_le a H δ _ hH hδ (hgap j k h))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp only [← mul_sum, ← sum_mul, pow_two]

/-- If the weighted average of a cosine sum exceeds `B` times the average weight,
the cosine sum exceeds `B` at some point of the window. -/
theorem exists_cosine_sum_gt_of_weighted_average_gt {κ : Type*} [Fintype κ]
    (v : ι → ℝ) (c : ι → ℂ) (d b θ : κ → ℝ) (a H B : ℝ) (hH : 0 < H)
    (havg : B * ((∫ t in a..a + H, weight v c t) / H) <
      (∫ t in a..a + H, weight v c t * ∑ i, d i * Real.cos (b i * t - θ i)) / H) :
    ∃ t ∈ Set.Icc a (a + H), B < ∑ i, d i * Real.cos (b i * t - θ i) := by
  by_contra h
  have hw : Continuous (weight v c) := by
    unfold weight orbitSum
    exact (continuous_finsetSum _ fun j _ ↦ (continuous_phase _).const_mul (c j)).norm.pow 2
  have hcos : Continuous (fun t : ℝ ↦ ∑ i, d i * Real.cos (b i * t - θ i)) := by
    apply continuous_finsetSum
    intro i _
    fun_prop
  have hIntegral :
      (∫ t in a..a + H, weight v c t * ∑ i, d i * Real.cos (b i * t - θ i)) ≤
        ∫ t in a..a + H, B * weight v c t := by
    apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right hH.le)
      ((hw.mul hcos).intervalIntegrable _ _) ((hw.const_mul B).intervalIntegrable _ _)
    intro t ht
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt fun hgt ↦ h ⟨t, ht, hgt⟩) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hIntegral
  rw [← mul_div_assoc] at havg
  exact havg.not_ge (div_le_div_of_nonneg_right hIntegral hH.le)

end LegendreConjecture.OrbitResonance

/-- info: 'LegendreConjecture.OrbitResonance.norm_shifted_weight_average_sub_resonance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OrbitResonance.norm_shifted_weight_average_sub_resonance_le

/-- info: 'LegendreConjecture.OrbitResonance.exists_cosine_sum_gt_of_weighted_average_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OrbitResonance.exists_cosine_sum_gt_of_weighted_average_gt
