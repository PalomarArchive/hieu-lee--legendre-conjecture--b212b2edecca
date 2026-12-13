module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Fourier inversion of the von Mangoldt series on the line `re s = 2`. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory ArithmeticFunction
open scoped ContDiff FourierTransform SchwartzMap

private noncomputable def verticalPoint (u : ℝ) : ℂ :=
  2 - (2 * Real.pi * u : ℝ) * Complex.I

private noncomputable def primeWeight (m : ℕ) : ℂ :=
  (vonMangoldt m : ℂ) / (m : ℂ) ^ 2

private noncomputable def inversePhase (x u : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * u * x : ℝ) * Complex.I)

private theorem norm_inversePhase (x u : ℝ) : ‖inversePhase x u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem continuous_inversePhase (x : ℝ) : Continuous (inversePhase x) := by
  unfold inversePhase
  fun_prop

private theorem summable_primeWeight : Summable primeWeight := by
  have hs := LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
  refine (show Summable (LSeries.term (fun m ↦ (vonMangoldt m : ℂ)) 2) from hs).congr ?_
  intro m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [primeWeight]
  · simp [LSeries.term_of_ne_zero hm, primeWeight]

private theorem vertical_series (u : ℝ) :
    -deriv riemannZeta (verticalPoint u) / riemannZeta (verticalPoint u) =
      ∑' m : ℕ, primeWeight m * inversePhase (Real.log m) u := by
  have hs : 1 < (verticalPoint u).re := by norm_num [verticalPoint, Complex.mul_re]
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries]
  apply tsum_congr
  intro m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [primeWeight]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hphase : (m : ℂ) ^ ((2 * Real.pi * u : ℝ) * Complex.I) =
      inversePhase (Real.log m) u := by
    rw [Complex.cpow_def_of_ne_zero hm', inversePhase]
    simp only [Complex.ofReal_mul, Complex.natCast_log]
    congr 1
    ac_rfl
  change LSeries.term (fun n ↦ (vonMangoldt n : ℂ)) (verticalPoint u) m = _
  rw [LSeries.term_def₀ (by simp), verticalPoint, neg_sub, sub_eq_add_neg,
    Complex.cpow_add _ _ hm', Complex.cpow_neg, Complex.cpow_ofNat, hphase, primeWeight,
    div_eq_mul_inv]
  ac_rfl

/-- The zeta logarithmic derivative weighted by the Fourier transform is integrable. -/
theorem vertical_inversion_integrable (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    Integrable (fun u : ℝ ↦ 𝓕 f u * (-deriv riemannZeta (2 - (2 * Real.pi * u : ℝ) * Complex.I) /
      riemannZeta (2 - (2 * Real.pi * u : ℝ) * Complex.I))) := by
  let F : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hf
  let G : 𝓢(ℝ, ℂ) := 𝓕 F
  change Integrable (fun u ↦ G u *
    (-deriv riemannZeta (verticalPoint u) / riemannZeta (verticalPoint u)))
  simp_rw [vertical_series]
  have hnorm (m : ℕ) (u : ℝ) :
      ‖primeWeight m * inversePhase (Real.log m) u‖ = ‖primeWeight m‖ := by
    rw [norm_mul, norm_inversePhase, mul_one]
  have hcont : Continuous (fun u ↦ ∑' m, primeWeight m * inversePhase (Real.log m) u) :=
    continuous_tsum (fun m ↦ (continuous_inversePhase _).const_mul (primeWeight m))
      summable_primeWeight.norm (fun m u ↦ (hnorm m u).le)
  refine (G.integrable.norm.mul_const (∑' m, ‖primeWeight m‖)).mono'
    (G.continuous.mul hcont).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [hnorm] using
    (norm_tsum_le_tsum_norm (f := fun m ↦ primeWeight m * inversePhase (Real.log m) u)
      (by simpa only [hnorm] using summable_primeWeight.norm))

/-- On the line `re s = 2`, Fourier inversion of the negative logarithmic derivative
of zeta gives the von Mangoldt sum weighted by `m⁻²`. -/
theorem vertical_inversion (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ u : ℝ, 𝓕 f u * (-deriv riemannZeta (2 - (2 * Real.pi * u : ℝ) * Complex.I) /
      riemannZeta (2 - (2 * Real.pi * u : ℝ) * Complex.I))) =
      ∑' m : ℕ, (vonMangoldt m : ℂ) / (m : ℂ) ^ 2 * f (Real.log m) := by
  let F : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hf
  let G : 𝓢(ℝ, ℂ) := 𝓕 F
  let K (m : ℕ) (u : ℝ) : ℂ := primeWeight m * (inversePhase (Real.log m) u * G u)
  have hK_norm (m : ℕ) (u : ℝ) : ‖K m u‖ = ‖primeWeight m‖ * ‖G u‖ := by
    simp only [K, norm_mul, norm_inversePhase, one_mul]
  have hK_int (m : ℕ) : Integrable (K m) := by
    refine (G.integrable.norm.const_mul ‖primeWeight m‖).mono'
      (((continuous_inversePhase _).mul G.continuous).const_mul _).aestronglyMeasurable ?_
    exact ae_of_all _ fun u ↦ (hK_norm m u).le
  have hK_sum : Summable (fun m ↦ ∫ u, ‖K m u‖) := by
    simpa only [hK_norm, integral_const_mul] using
      summable_primeWeight.norm.mul_right (∫ u, ‖G u‖)
  have hK_inv (m : ℕ) : (∫ u, K m u) = primeWeight m * f (Real.log m) := by
    have hinv := congrArg (fun H : 𝓢(ℝ, ℂ) ↦ H (Real.log m))
      (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) F)
    change (𝓕⁻ G : 𝓢(ℝ, ℂ)) (Real.log m) = f (Real.log m) at hinv
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hinv
    rw [show (∫ u, K m u) =
        primeWeight m * ∫ u, inversePhase (Real.log m) u * G u by
      simp only [K, integral_const_mul]]
    congr 1
    simpa only [inversePhase, Real.inner_apply, smul_eq_mul, mul_assoc] using hinv
  change (∫ u, G u * (-deriv riemannZeta (verticalPoint u) / riemannZeta (verticalPoint u))) =
    ∑' m, primeWeight m * f (Real.log m)
  calc
    _ = ∫ u, ∑' m, K m u := by
      apply integral_congr_ae
      refine ae_of_all _ fun u ↦ ?_
      change G u * (-deriv riemannZeta (verticalPoint u) / riemannZeta (verticalPoint u)) =
        ∑' m, K m u
      rw [vertical_series, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by unfold K; ac_rfl
    _ = ∑' m, ∫ u, K m u := (integral_tsum_of_summable_integral_norm hK_int hK_sum).symm
    _ = _ := tsum_congr hK_inv

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.vertical_inversion' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.vertical_inversion

/-- info: 'LegendreConjecture.OneSidedZeros.vertical_inversion_integrable' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.vertical_inversion_integrable
