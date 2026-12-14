module

public import LegendreConjecture.SineLeakage
public import LegendreConjecture.SineOptimality

import all LegendreConjecture.SinePeriod
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The sine probe is an extremizer for the exterior leakage bound at fixed Fourier bandwidth. -/

public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real Set
open scoped FourierTransform

variable {β : ℝ}

private theorem fourier_scaled_probeWindow (hβ : 0 < β) :
    𝓕 (fun ξ ↦ probeWindow β 0 (probePeriod β * ξ)) =
      fun u ↦ (probeKernel β u : ℂ) := by
  have hP : 0 < probePeriod β := div_pos (mul_pos zero_lt_two pi_pos) hβ
  have hscale : β * probePeriod β = 2 * π := by
    rw [probePeriod, mul_comm β, div_mul_cancel₀ _ hβ.ne']
  funext u
  calc
    𝓕 (fun ξ ↦ probeWindow β 0 (probePeriod β * ξ)) u =
        ∫ ξ, probeWindow β u (probePeriod β * ξ) := by
      rw [fourier_real_eq_integral_exp_smul]
      congr 1 with ξ
      have hphase : -β * (probePeriod β * ξ) * u = -2 * π * ξ * u := by
        calc
          -β * (probePeriod β * ξ) * u = -(β * probePeriod β) * ξ * u := by ring
          _ = -2 * π * ξ * u := by rw [hscale, neg_mul (2 : ℝ) π]
      simp only [probeWindow, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        mul_one, smul_eq_mul, hphase]
      rw [mul_comm]
    _ = (probeKernel β u : ℂ) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hP),
        probeWindow_integral hβ, Complex.real_smul, ← Complex.ofReal_mul,
        inv_mul_cancel_left₀ hP.ne']

/-- In Mathlib's Fourier convention the probe transforms to the rescaled sine window. -/
theorem fourier_probeKernel (hβ : 0 < β) (hu : β < π) (ξ : ℝ) :
    𝓕 (fun u ↦ (probeKernel β u : ℂ)) ξ =
      (sin (β * max 0 (1 - |probePeriod β * ξ|)) : ℂ) := by
  have hP : 0 < probePeriod β := div_pos (mul_pos zero_lt_two pi_pos) hβ
  have hcompact : HasCompactSupport (probeWindow β 0) :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦
      probeWindow_eq_zero (le_of_not_ge fun hx' ↦ hx (abs_le.mp hx'))
  let G : ℝ → ℂ := fun x ↦ probeWindow β 0 (probePeriod β * x)
  have hG : Continuous G :=
    (continuous_probeWindow β 0).comp (continuous_const.mul continuous_id)
  have hiG : Integrable G :=
    ((continuous_probeWindow β 0).integrable_of_hasCompactSupport hcompact).comp_mul_left' hP.ne'
  have htransform : 𝓕 G = fun u ↦ (probeKernel β u : ℂ) := fourier_scaled_probeWindow hβ
  have hiT : Integrable (𝓕 G) := by
    rw [htransform]
    exact (probeKernel_integrable hβ hu).ofReal
  have hinv := congrFun (hG.fourierInv_fourier_eq hiG hiT) (-ξ)
  rw [fourierInv_eq_fourier_neg, neg_neg, htransform] at hinv
  simpa only [G, probeWindow, mul_neg, abs_neg, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one] using hinv

/-- The probe's Fourier transform vanishes at and beyond both bandwidth endpoints. -/
theorem probeKernel_bandlimit (hβ : 0 < β) (hu : β < π) (ξ : ℝ)
    (hξ : 1 / probePeriod β ≤ |ξ|) : 𝓕 (fun u ↦ (probeKernel β u : ℂ)) ξ = 0 := by
  have hP : 0 < probePeriod β := div_pos (mul_pos zero_lt_two pi_pos) hβ
  have h : 1 ≤ |probePeriod β * ξ| := by
    rw [abs_mul, abs_of_pos hP, mul_comm]
    exact (div_le_iff₀ hP).mp hξ
  rw [fourier_probeKernel hβ hu, max_eq_left (sub_nonpos.mpr h), mul_zero, sin_zero,
    Complex.ofReal_zero]

/-- The probe attains the least exterior positive leakage at its mass and bandwidth. -/
theorem probeKernel_exterior_leakage_isLeast (hβ : 0 < β) (hu : β < π) :
    IsLeast {L : ℝ | ∃ f : ℝ → ℝ, Integrable f ∧ (∫ x, f x) = sin β ∧
      (∀ ξ : ℝ, 1 / probePeriod β < |ξ| → 𝓕 (fun x ↦ (f x : ℂ)) ξ = 0) ∧
      (∫ x in {x : ℝ | 1 < |x|}, max (f x) 0) = L} ((1 - β / π) * sin β) := by
  refine ⟨⟨probeKernel β, probeKernel_integrable hβ hu, probeKernel_integral hβ hu,
    fun ξ hξ ↦ probeKernel_bandlimit hβ hu ξ hξ.le, probeKernel_leakage hβ hu⟩, ?_⟩
  rintro L ⟨f, hf, hmass, hband, rfl⟩
  have hratio : 2 / probePeriod β = β / π := by
    rw [probePeriod]
    field_simp [hβ.ne', pi_ne_zero]
  simpa only [hratio, hmass] using
    exterior_leakage_ge_of_bandlimit (two_lt_probePeriod hβ hu) hf hband

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.fourier_probeKernel' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.fourier_probeKernel

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_bandlimit' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_bandlimit

/-- info: 'LegendreConjecture.OneSidedZeros.probeKernel_exterior_leakage_isLeast' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probeKernel_exterior_leakage_isLeast
