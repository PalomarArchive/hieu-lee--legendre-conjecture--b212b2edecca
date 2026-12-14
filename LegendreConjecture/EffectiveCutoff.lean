module

public import LegendreConjecture.SquareExplicitFormula
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import all LegendreConjecture.FullCutoff
import LegendreConjecture.LocalVariance
import all LegendreConjecture.OneSidedZeros
import all LegendreConjecture.ZetaUnitCount
import LegendreConjecture.SchwartzDensity
import LegendreConjecture.ShellEnergy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-height spectral certificates for individual square intervals and for the
tail beyond the kernel-checked prefix. -/

public section
noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Finset Real MeasureTheory
open scoped ContDiff FourierTransform

/-- A fixed, explicitly evaluable smooth profile equal to one on the middle half. -/
@[expose] def effectiveBump (v : ℝ) : ℝ := smoothTransition (4 / 3 * (1 - v ^ 2))

theorem effectiveBump_smooth : SmoothBump effectiveBump where
  nonneg v := smoothTransition.nonneg _
  le_one v := smoothTransition.le_one _
  support v hv := smoothTransition.zero_of_nonpos (by
    rw [← sq_abs v]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (abs_nonneg v)])
  smooth := smoothTransition.contDiff.comp (by fun_prop)
  center := smoothTransition.one_of_one_le (by norm_num)
  even v := by simp [effectiveBump]

private theorem majorant_sum_le : (∑' k, majorant k) ≤ 3 := by
  let f (x : ℝ) := x ^ (-(3 / 2 : ℝ))
  have hanti : AntitoneOn f (Set.Ici ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    exact fun x hx y _ hxy ↦
      Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hx]) hxy (by norm_num)
  have hi : IntegrableOn f (Set.Ioi ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have htail := hanti.tsum_comp_add_le_integral 1 hi (fun x hx ↦ by
    have hx' : (1 : ℝ) < x := by simpa only [Nat.cast_one] using Set.mem_Ioi.mp hx
    exact rpow_nonneg (by linarith) _)
  dsimp only [f] at htail
  rw [Nat.cast_one, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one] at htail
  norm_num at htail
  rw [summable_majorant.tsum_eq_zero_add]
  simp only [majorant, Nat.cast_zero, zero_add, one_rpow, Nat.cast_add, Nat.cast_one, add_assoc]
  simp only [add_assoc] at htail
  linarith only [htail]

/-- An explicit version of the unit-strip bound, with analytic multiplicity. -/
theorem zeta_unit_count_156 (t : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.im ∧ |z.im - t| ≤ 1) :
    (∑ z ∈ S, zeroMass z) ≤ 156 * log (|t| + 10) := by
  let X := |t| + 10
  have hX : 8 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hD : (1 / 52 : ℝ) ≤ log ((13 / 3) / (17 / 4)) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (51 / 52 : ℝ))
    rw [show (51 / 52 : ℝ) = ((13 / 3) / (17 / 4))⁻¹ by norm_num, log_inv] at h
    linarith
  have hq : 0 < log ((13 / 3) / (17 / 4)) := by linarith
  have hA : 0 < 2 * (1 + ∑' k, majorant k) := by
    have h : 0 ≤ ∑' k, majorant k := tsum_nonneg (fun k ↦ by unfold majorant; positivity)
    linarith
  refine (zeta_disk_bound t S hS).trans ?_
  change log (2 * (1 + ∑' k, majorant k) * X ^ 2) /
    log ((13 / 3) / (17 / 4)) ≤ 156 * log X
  refine (div_le_iff₀ hq).mpr ?_
  have hL := log_nonneg (show 1 ≤ X by linarith)
  calc
    _ ≤ log (X ^ 3) := by
      apply log_le_log (mul_pos hA (by positivity))
      rw [pow_succ X 2, mul_comm (X ^ 2)]
      exact mul_le_mul_of_nonneg_right (by linarith [majorant_sum_le]) (sq_nonneg X)
    _ = 3 * log X := by rw [log_pow]; norm_num
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hD hL]

/-- The inverse-square sum with an extra square-root weight is bounded uniformly. -/
private theorem normalized_zero_tail {S : Finset ℂ}
    (hS : ∀ z ∈ S, riemannZeta z = 0 ∧ 1 < z.im) :
    (∑ z ∈ S, (zeroMass z / sqrt (z.im + 10)) / z.im ^ 2) ≤ 2496 := by
  rw [show (2496 : ℝ) = 4 * 624 by norm_num]
  apply exterior_mass_of_bins S (fun z ↦ zeroMass z / sqrt (z.im + 10)) Complex.im
    (fun z _ ↦ div_nonneg (zeroMass_nonneg z) (sqrt_nonneg _)) (B := 624) (by norm_num) ?_ ?_
  · intro x
    let U := S.filter fun z ↦ x ≤ z.im ∧ z.im ≤ x + 1
    have hlog : 0 < log (|x| + 10) := log_pos (by linarith [abs_nonneg x])
    have hunit := zeta_unit_count_156 x U (by
      intro z hz
      obtain ⟨hzS,hlo,hhi⟩ := mem_filter.mp hz
      exact ⟨(hS z hzS).1, (by linarith [(hS z hzS).2]), abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    change (∑ z ∈ U, _) ≤ _
    calc
      _ ≤ ∑ z ∈ U, (4 / log (|x| + 10)) * zeroMass z := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hzS,hlo,hhi⟩ := mem_filter.mp hz
        have hz1 := (hS z hzS).2
        have hzpos : 0 < sqrt (z.im + 10) := sqrt_pos_of_pos (by linarith)
        have hxpos : 0 < sqrt (|x| + 10) := sqrt_pos_of_pos (by linarith [abs_nonneg x])
        have hx : |x| ≤ z.im + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hroot : sqrt (|x| + 10) ≤ 2 * sqrt (z.im + 10) := by
          apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
          rw [mul_pow, sq_sqrt (by linarith [abs_nonneg x]), sq_sqrt (by linarith)]
          linarith
        have hlog' := log_le_sub_one_of_pos hxpos
        rw [log_sqrt (by linarith [abs_nonneg x])] at hlog'
        rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_right _ (zeroMass_nonneg z)
        exact (le_div_iff₀ hlog).2 (by
          rw [← div_eq_inv_mul]
          exact (div_le_iff₀ hzpos).2 (by linarith))
      _ ≤ (4 / log (|x| + 10)) * (156 * log (|x| + 10)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hunit (by positivity)
      _ = _ := by field_simp; norm_num
  · intro z hz
    have him := (hS z hz).2
    rw [abs_of_pos (by linarith : 0 < z.im)]
    exact him

/-- An absolute Fourier moment of the test profile. -/
@[expose] def cutoffMoment (η : ℝ → ℝ) : ℝ :=
  ∫ s, (1 + |s|) ^ 3 * |cosineDensity η s|

theorem cutoffMoment_nonneg (η : ℝ → ℝ) : 0 ≤ cutoffMoment η :=
  integral_nonneg fun _ ↦ by positivity

/-- A compact quadrature bound for the absolute Fourier moment. -/
@[expose] def compactMomentBound (η : ℝ → ℝ) : ℝ :=
  8 * ((2 * π) ^ 5 * (∫ v in (-1 : ℝ)..1, |η v|) +
    ∫ v in (-1 : ℝ)..1, ‖iteratedDeriv 5 (fun x : ℝ ↦ (η x : ℂ)) v‖)

theorem cutoffMoment_le_compactMomentBound {η : ℝ → ℝ} (hη : SmoothBump η) :
    cutoffMoment η ≤ compactMomentBound η := by
  let c : ℝ := 2 * π
  let f (x : ℝ) : ℂ := η x
  have hc : 1 ≤ c := by dsimp [c]; linarith [pi_gt_three]
  have hc0 : 0 < c := by linarith
  have hzero (x : ℝ) (hx : x ∉ Set.Ioc (-1 : ℝ) 1) : f x = 0 := by
    have hh : 1 ≤ |x| := le_of_not_gt fun h ↦
      hx ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
    simp [f, hη.support x hh]
  have hsupport : tsupport f ⊆ Set.Icc (-1 : ℝ) 1 :=
    closure_minimal (fun x hx ↦ by
      by_contra hh
      exact hx (hzero x fun hm ↦ hh (Set.Ioc_subset_Icc_self hm))) isClosed_Icc
  have hfs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hη.smooth
  have hds (k : ℕ) : tsupport (iteratedDeriv k f) ⊆ Set.Icc (-1 : ℝ) 1 := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hsupport
    | succ k hk => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans hk
  have hdi (k : ℕ) : Integrable (iteratedDeriv k f) :=
    (hfs.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc (fun x hx ↦
        notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ hx (hds k hm)) |>.eq_of_nhds))
  have hfd : Integrable f := by simpa only [iteratedDeriv_zero] using hdi 0
  have hφ (s : ℝ) : cosineDensity η s = (𝓕 f (s / c)).re / c := by
    rw [cosineDensity, intervalIntegral.integral_div]
    congr 1
    rw [intervalIntegral.integral_of_le (by norm_num), fourier_real_eq_integral_exp_smul]
    let K (v : ℝ) := Complex.exp ((↑(-2 * π * v * (s / c)) : ℂ) * Complex.I) * f v
    change (∫ v in Set.Ioc (-1 : ℝ) 1, η v * cos (s * v)) = Complex.reCLM (∫ v, K v)
    have hK : Integrable K := by
      have hfcont := hfs.continuous
      refine hfd.mono ((by unfold K; fun_prop : Continuous K).aestronglyMeasurable) ?_
      exact ae_of_all _ fun v ↦ by
        dsimp only [K]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← Complex.reCLM.integral_comp_comm hK, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      exact ae_of_all _ fun v ↦ by
        change η v * cos (s * v) = (K v).re
        unfold K
        have hangle : -2 * π * v * (s / c) = -(s * v) := by
          dsimp [c]
          field_simp [pi_ne_zero]
        rw [hangle, Complex.mul_re, Complex.exp_ofReal_mul_I_re, cos_neg]
        simp [f, mul_comm]
    · intro v hv
      have hz := congrArg Complex.re (hzero v hv)
      simp only [f, Complex.ofReal_re, Complex.zero_re] at hz
      rw [hz, zero_mul]
  have hD (k : ℕ) : (∫ v, ‖iteratedDeriv k f v‖) =
      ∫ v in (-1 : ℝ)..1, ‖iteratedDeriv k f v‖ := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro v hv
    rw [(notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ hv (hds k hm))).eq_of_nhds,
      Pi.zero_apply, norm_zero]
  let D := c ^ 5 * (∫ v in (-1 : ℝ)..1, |η v|) +
    ∫ v in (-1 : ℝ)..1, ‖iteratedDeriv 5 f v‖
  have hpoint (s : ℝ) :
      (1 + |s|) ^ 3 * |cosineDensity η s| ≤ (16 * D / c) * (1 + s ^ 2)⁻¹ := by
    have hbound := one_add_pow_mul_norm_fourier_le (n := 5) (f := f) (hfs.of_le (by simp))
      (fun k _ ↦ hdi k) (s / c)
    have hfreq : (1 + |s| ^ 5) * ‖𝓕 f (s / c)‖ ≤ D := by
      have hm := mul_le_mul_of_nonneg_left hbound (pow_nonneg hc0.le 5)
      have hnorm : (∫ v, ‖f v‖) = ∫ v in (-1 : ℝ)..1, |η v| := by
        simpa only [iteratedDeriv_zero, f, Complex.norm_real, Real.norm_eq_abs] using hD 0
      have hleft :
          c ^ 5 * ((1 + |s / c| ^ 5) * ‖𝓕 f (s / c)‖) =
            (c ^ 5 + |s| ^ 5) * ‖𝓕 f (s / c)‖ := by
        rw [abs_div, abs_of_pos hc0, div_pow]
        field_simp [hc0.ne']
      have hright :
          c ^ 5 * ((∫ v, ‖f v‖) + (c ^ 5)⁻¹ * ∫ v, ‖iteratedDeriv 5 f v‖) = D := by
        rw [hnorm, hD 5]
        unfold D
        field_simp [hc0.ne']
      rw [hleft, hright] at hm
      exact (mul_le_mul_of_nonneg_right
        (add_le_add (one_le_pow₀ (n := 5) hc) (le_refl (|s| ^ 5))) (norm_nonneg _)).trans hm
    have hpoly : (1 + |s|) ^ 3 * (1 + s ^ 2) ≤ 16 * (1 + |s| ^ 5) := by
      rw [← sq_abs]
      by_cases hs : |s| ≤ 1
      · calc
          _ ≤ (2 : ℝ) ^ 3 * 2 := by
            gcongr
            · linarith
            · nlinarith [mul_nonneg (abs_nonneg s) (sub_nonneg.mpr hs)]
          _ ≤ _ := by nlinarith [pow_nonneg (abs_nonneg s) 5]
      · calc
          _ ≤ (2 * |s|) ^ 3 * (2 * |s| ^ 2) := by
            gcongr
            · linarith
            · nlinarith [mul_nonneg (abs_nonneg s) (sub_nonneg.mpr (le_of_not_ge hs))]
          _ ≤ _ := by ring_nf; linarith
    have hs0 : 0 < 1 + s ^ 2 := by positivity
    rw [hφ, abs_div, abs_of_pos hc0, ← mul_div_assoc, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hc0, ← div_eq_mul_inv, le_div_iff₀ hs0]
    calc
      _ = ((1 + |s|) ^ 3 * (1 + s ^ 2)) * |(𝓕 f (s / c)).re| := by ring
      _ ≤ (16 * (1 + |s| ^ 5)) * ‖𝓕 f (s / c)‖ :=
        mul_le_mul hpoly (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
      _ ≤ 16 * D := by rw [mul_assoc]; gcongr
  obtain ⟨_,_,hm⟩ := cosine_density_moments hη.smooth hη.support hη.center
  have hi := integral_mono hm (integrable_inv_one_add_sq.const_mul (16 * D / c)) hpoint
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hi
  have hr : 16 * D / c * π = 8 * D := by dsimp [c]; field_simp; ring
  rw [hr] at hi
  exact hi

/-- The smoothed signed cosine sum through a finite height. -/
@[expose] def truncatedCosine (η : ℝ → ℝ) (n : ℕ) (H V : ℝ) : ℝ :=
  ∑ z ∈ positiveZeros H, softTerm (cosineDensity η) n V z

private theorem tail_denominator {H V γ : ℝ} (hH : 10 ≤ H) (hV : 2 * V ≤ H) (hγ : H < γ) :
    1 / (1 + |γ - V|) ^ 3 ≤ (16 / sqrt H) * ((1 / sqrt (γ + 10)) / γ ^ 2) := by
  have hγ0 : 0 < γ := by linarith
  have hH0 : 0 < H := by linarith
  have hvγ : 0 ≤ γ - V := by linarith
  rw [abs_of_nonneg hvγ]
  have hhalf : γ / 2 ≤ 1 + (γ - V) := by linarith
  have hroot : sqrt H * sqrt (γ + 10) ≤ 2 * γ := by
    have h1 : sqrt H ≤ sqrt γ := sqrt_le_sqrt hγ.le
    have h2 : sqrt (γ + 10) ≤ 2 * sqrt γ := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow, sq_sqrt (by positivity), sq_sqrt hγ0.le]
      linarith
    calc
      _ ≤ sqrt γ * (2 * sqrt γ) :=
        mul_le_mul h1 h2 (sqrt_nonneg _) (sqrt_nonneg _)
      _ = 2 * γ := by rw [← mul_assoc, mul_comm (sqrt γ) 2, mul_assoc, ← pow_two,
        sq_sqrt hγ0.le]
  calc
    _ ≤ 1 / (γ / 2) ^ 3 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) hhalf 3
    _ = 8 / γ ^ 3 := by ring
    _ ≤ _ := by
      rw [div_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = 8 * (sqrt H * sqrt (γ + 10)) * γ ^ 2 := by ring
        _ ≤ 8 * (2 * γ) * γ ^ 2 := by gcongr
        _ = _ := by ring

/-- A proved error for a finite list of actual zeros. It tends to zero as H grows
with the test profile and the cutoff fixed. -/
theorem truncatedCosine_error {η : ℝ → ℝ} (hη : SmoothBump η) (n : ℕ) {H V : ℝ}
    (hH : 10 ≤ H) (hV : 0 ≤ V) (hVH : 2 * V ≤ H) :
    |softC (cosineDensity η) n V - truncatedCosine η n H V| ≤
      39936 * cutoffMoment η / sqrt H := by
  classical
  obtain ⟨hφ, hmass, hmoment⟩ := cosine_density_moments hη.smooth hη.support hη.center
  let f := softTerm (cosineDensity η) n V
  let F := positiveZeros H
  let inside (z : ℂ) := if z ∈ F then f z else 0
  let error (z : ℂ) := f z - inside z
  have hM := cutoffMoment_nonneg η
  have hinside (z : ℂ) (hz : z ∉ F) : inside z = 0 := ite_eq_right hz
  have hfinite (S : Finset ℂ) : (∑ z ∈ S, |error z|) ≤ 39936 * cutoffMoment η / sqrt H := by
    let U := S.filter fun z ↦ riemannZeta z = 0 ∧ H < z.im
    have hU (z : ℂ) (hz : z ∈ U) : riemannZeta z = 0 ∧ H < z.im := (mem_filter.mp hz).2
    calc
      _ = ∑ z ∈ U, |error z| := by
        symm
        apply sum_filter_of_ne
        intro z _ herr
        by_contra hz
        by_cases hzF : z ∈ F
        · simp [error, inside, hzF] at herr
        · have hnot : ¬ (riemannZeta z = 0 ∧ 0 < z.im) := by
            intro hz0
            exact hz ⟨hz0.1, lt_of_not_ge fun hh ↦ hzF (mem_positiveZeros.mpr ⟨hz0.1,hz0.2,hh⟩)⟩
          simp [error, inside, hzF, f, softTerm, hnot] at herr
      _ ≤ ∑ z ∈ U, (16 * cutoffMoment η / sqrt H) *
          ((zeroMass z / sqrt (z.im + 10)) / z.im ^ 2) := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hz0,hzg⟩ := hU z hz
        have hzi : 0 < z.im := by linarith
        have hnot : ¬ z.im ≤ V := by linarith
        have hzF : z ∉ F := fun hf ↦ hzg.not_ge (mem_positiveZeros.mp hf).2.2
        have hI := abs_softIndicator_sub_le hφ hmass hmoment hV hzi.le
        rw [ite_eq_right hnot, sub_zero] at hI
        have hc : |zeroMass z * cos (z.im * log (squareCenter n))| ≤ zeroMass z := by
          rw [abs_mul, abs_of_nonneg (zeroMass_nonneg z)]
          exact mul_le_of_le_one_right (zeroMass_nonneg z) (abs_cos_le_one _)
        have hzero : riemannZeta z = 0 ∧ 0 < z.im := ⟨hz0,hzi⟩
        simp only [error, hinside z hzF, sub_zero, f, softTerm, ite_eq_left hzero]
        rw [abs_mul]
        calc
          _ ≤ zeroMass z * (cutoffMoment η / (1 + |z.im - V|) ^ 3) :=
            mul_le_mul hc hI (abs_nonneg _) (zeroMass_nonneg z)
          _ ≤ _ := by
            calc
              _ = (zeroMass z * cutoffMoment η) * (1 / (1 + |z.im - V|) ^ 3) := by ring
              _ ≤ (zeroMass z * cutoffMoment η) *
                  ((16 / sqrt H) * ((1 / sqrt (z.im + 10)) / z.im ^ 2)) :=
                mul_le_mul_of_nonneg_left (tail_denominator hH hVH hzg)
                  (mul_nonneg (zeroMass_nonneg z) hM)
              _ = _ := by ring
      _ = (16 * cutoffMoment η / sqrt H) *
          ∑ z ∈ U, (zeroMass z / sqrt (z.im + 10)) / z.im ^ 2 := (mul_sum ..).symm
      _ ≤ (16 * cutoffMoment η / sqrt H) * 2496 :=
        mul_le_mul_of_nonneg_left
          (normalized_zero_tail fun z hz ↦ ⟨(hU z hz).1, by linarith [(hU z hz).2]⟩)
          (by positivity)
      _ = _ := by ring
  have habs : Summable (fun z ↦ |error z|) :=
    summable_of_sum_le (fun z ↦ abs_nonneg _) hfinite
  have hins : Summable inside := summable_of_ne_finset_zero hinside
  have hf : Summable f := by simpa only [error, sub_add_cancel] using habs.of_abs.add hins
  have hsum : (∑' z, inside z) = truncatedCosine η n H V := by
    rw [tsum_eq_sum hinside, truncatedCosine]
    exact sum_congr rfl fun z hz ↦ ite_eq_left hz
  rw [softC, ← hsum, ← hf.tsum_sub hins]
  calc
    _ ≤ ∑' z, |error z| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := error) (by simpa only [Real.norm_eq_abs] using habs)
    _ ≤ _ := Real.tsum_le_of_sum_le (fun z ↦ abs_nonneg _) hfinite

private theorem continuous_kernel_integral {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous (fun t ↦ ∫ v in (-1 : ℝ)..1, f v * kernel (height n * v) t) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry kernel
  fun_prop

/-- The cutoff-smoothed cosine statistic, expressed using compact integrals. -/
@[expose] def truncatedSignal (η : ℝ → ℝ) (n : ℕ) (H t : ℝ) : ℝ :=
  ∑ z ∈ positiveZeros H, (zeroMass z * cos (z.im * log (squareCenter n))) *
    (∫ v in (-1 : ℝ)..1, (η v * cos (z.im * v)) * kernel (height n * v) t)

private theorem continuous_truncatedSignal {η : ℝ → ℝ} (hη : Continuous η)
    (n : ℕ) (H : ℝ) : Continuous (truncatedSignal η n H) := by
  unfold truncatedSignal
  apply continuous_finsetSum
  intro z _
  exact (continuous_kernel_integral (hη.mul (by fun_prop)) n).const_mul _

theorem truncatedSignal_eq {η : ℝ → ℝ} (hη : Continuous η) (n : ℕ) (H : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    truncatedSignal η n H t = truncatedCosine η n H (t * height n) / height n := by
  classical
  rw [truncatedSignal, truncatedCosine, sum_div]
  apply sum_congr rfl
  intro z hz
  obtain ⟨hz0,hzi,_⟩ := mem_positiveZeros.mp hz
  rw [softTerm, ite_eq_left ⟨hz0,hzi⟩, softIndicator_cosineDensity hη n ht]
  have hT : height n ≠ 0 := ne_of_gt (by unfold height; positivity)
  rw [mul_left_comm (zeroMass z * _) (height n), mul_div_cancel_left₀ _ hT]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  ring

/-- Weighted signed finite zero average at the square center. -/
@[expose] def truncatedCutoffAverage (η : ℝ → ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * π, weight t * truncatedSignal η n H t

/-- The corresponding weighted average of the pole term. -/
@[expose] def cutoffPole (η : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * π, weight t * poleContribution (poleProfile η) n t

private theorem integrated_kernel_transform {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    (∫ t in (0 : ℝ)..2 * π, weight t * (∫ v in (-1 : ℝ)..1, f v * kernel (height n * v) t)) =
      ∫ v in (-1 : ℝ)..1, f v * fullKernel (height n * v) := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have hv : (-1 : ℝ) ≤ 1 := by norm_num
  have hc : Continuous (fun p : ℝ × ℝ ↦ weight p.1 * (f p.2 * kernel (height n * p.2) p.1)) := by
    unfold weight kernel
    fun_prop
  have hi : Integrable (fun p : ℝ × ℝ ↦ weight p.1 * (f p.2 * kernel (height n * p.2) p.1))
      ((volume.restrict (Set.Ioc 0 (2 * π))).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  calc
    _ = ∫ t in (0 : ℝ)..2 * π, ∫ v in (-1 : ℝ)..1,
        weight t * (f v * kernel (height n * v) t) := by
      simp_rw [intervalIntegral.integral_const_mul]
    _ = ∫ v in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..2 * π,
        weight t * (f v * kernel (height n * v) t) := by
      simpa only [intervalIntegral.integral_of_le hπ, intervalIntegral.integral_of_le hv] using
        integral_integral_swap (f := fun t v : ℝ ↦ weight t * (f v * kernel (height n * v) t)) hi
    _ = _ := by
      simp_rw [mul_left_comm (weight _) (f _), intervalIntegral.integral_const_mul, fullKernel]

/-- The finite zero statistic needs one compact transform integral per ordinate. -/
theorem truncatedCutoffAverage_eq_sum {η : ℝ → ℝ} (hη : Continuous η) (n : ℕ) (H : ℝ) :
    truncatedCutoffAverage η n H = ∑ z ∈ positiveZeros H,
      (zeroMass z * cos (z.im * log (squareCenter n))) *
        (∫ v in (-1 : ℝ)..1, (η v * cos (z.im * v)) * fullKernel (height n * v)) := by
  simp only [truncatedCutoffAverage, truncatedSignal, mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro z _
    simp_rw [mul_left_comm (weight _) (zeroMass z * _), intervalIntegral.integral_const_mul]
    have hc : Continuous (fun v ↦ η v * cos (z.im * v)) := by fun_prop
    rw [integrated_kernel_transform hc n]
  · intro z _
    have hc := continuous_kernel_integral (hη.mul (by fun_prop : Continuous fun v ↦
      cos (z.im * v))) n
    exact (continuous_weight.mul (hc.const_mul _)).intervalIntegrable _ _

theorem cutoffPole_eq_integral {η : ℝ → ℝ} (hη : Continuous η) (n : ℕ) :
    cutoffPole η n =
      sqrt (squareCenter n) * ∫ v in (-1 : ℝ)..1, poleProfile η v * fullKernel (height n * v) := by
  unfold cutoffPole poleContribution
  simp_rw [mul_left_comm (weight _) (sqrt _), intervalIntegral.integral_const_mul]
  have hf : Continuous (poleProfile η) := by unfold poleProfile; fun_prop
  rw [integrated_kernel_transform hf n]

/-- The combined allowance for the trivial zeros and the omitted positive ordinates. -/
@[expose] def cutoffTailError (η : ℝ → ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  4 * π / (n : ℝ) ^ 2 + 79872 * compactMomentBound η / (height n * sqrt H)

/-- A height that makes the contribution of omitted ordinates at most ε. -/
@[expose] def cutoffHeight (η : ℝ → ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  max 10 (max (4 * π * height n) ((79872 * compactMomentBound η / (height n * ε)) ^ 2))

theorem cutoffHeight_spec (η : ℝ → ℝ) (n : ℕ) {ε H : ℝ}
    (hε : 0 < ε) (hH : cutoffHeight η n ε ≤ H) :
    10 ≤ H ∧ 4 * π * height n ≤ H ∧
      cutoffTailError η n H ≤ 4 * π / (n : ℝ) ^ 2 + ε := by
  unfold cutoffHeight at hH
  have hH0 : 10 ≤ H := (le_max_left _ _).trans hH
  have hH1 : 4 * π * height n ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have hT : 0 < height n := by unfold height; positivity
  have hS : 79872 * compactMomentBound η / (height n * ε) ≤ sqrt H :=
    le_sqrt_of_sq_le (((le_max_right _ _).trans (le_max_right _ _)).trans hH)
  have hs := (div_le_iff₀ (mul_pos hT hε)).mp hS
  refine ⟨hH0,hH1,add_le_add le_rfl ((div_le_iff₀ (mul_pos hT
    (sqrt_pos_of_pos (by linarith : 0 < H)))).mpr ?_)⟩
  calc
    _ ≤ sqrt H * (height n * ε) := hs
    _ = _ := by ring

/-- Under RH, a finite signed zero statistic gives a lower bound for the prime mass.
The height may be tuned independently at each square. -/
theorem effective_cutoff_prime_mass (rh : RiemannHypothesis) {η : ℝ → ℝ}
    (hη : SmoothBump η) {n : ℕ} (hn : 4 ≤ n) {H : ℝ} (hH : 10 ≤ H)
    (hheight : 4 * π * height n ≤ H) :
    cutoffPole η n - 2 * truncatedCutoffAverage η n H - cutoffTailError η n H ≤
      properPowerBound n + (∑ p ∈ primesBetweenSquares n, log p) / n := by
  let P := poleContribution (poleProfile η) n
  let Z := truncatedSignal η n H
  let E := cutoffTailError η n H
  have hf := localExplicitFormula_of_rh rh hη hn
  have hT : 0 < height n := by unfold height; positivity
  have hcη := hη.smooth.continuous
  have hP : Continuous P := (continuous_kernel_integral
    (hcη.mul (by fun_prop : Continuous fun v : ℝ ↦ exp (v / 2))) n).const_mul _
  have hZ : Continuous Z := continuous_truncatedSignal hcη n H
  have hw := continuous_weight
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have hle (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (2 * π)) :
      P t - 2 * Z t - E ≤ primeSignal η n t := by
    have hV : 0 ≤ t * height n := mul_nonneg ht.1 hT.le
    have hVH : 2 * (t * height n) ≤ H := by
      calc
        _ ≤ 2 * ((2 * π) * height n) := by gcongr; exact ht.2
        _ = 4 * π * height n := by ring
        _ ≤ _ := hheight
    have hz := (abs_le.mp (truncatedCosine_error hη n hH hV hVH)).2
    have hsoft : softC (cosineDensity η) n (t * height n) / height n - Z t ≤
        39936 * compactMomentBound η / sqrt H / height n := by
      change softC (cosineDensity η) n (t * height n) / height n -
        truncatedSignal η n H t ≤ _
      rw [truncatedSignal_eq hcη n H ht.1, ← sub_div]
      refine div_le_div_of_nonneg_right (hz.trans ?_) hT.le
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cutoffMoment_le_compactMomentBound hη) (by norm_num))
        (sqrt_nonneg H)
    have htriv := (le_abs_self (trivialContribution η n t)).trans
      (trivialContribution_bound
        (fun v ↦ by rw [abs_of_nonneg (hη.nonneg v)]; exact hη.le_one v) hn ht.1)
    have htriv' := htriv.trans
      (div_le_div_of_nonneg_right (show 2 * t ≤ 4 * π by linarith [ht.2]) (sq_nonneg (n : ℝ)))
    have hform := smoothResidual_eq_zero hη hf ht
    change P t - trivialContribution η n t - primeSignal η n t -
      2 * (softC (cosineDensity η) n (t * height n) / height n) = 0 at hform
    unfold E cutoffTailError
    rw [div_div, mul_comm (sqrt H) (height n)] at hsoft
    simp only [mul_div_assoc] at hsoft htriv' ⊢
    linarith only [hform, hsoft, htriv']
  have hl : (∫ t in (0 : ℝ)..2 * π, weight t * (P t - 2 * Z t - E)) ≤
      ∫ t in (0 : ℝ)..2 * π, weight t * primeSignal η n t :=
    intervalIntegral.integral_mono_on hπ
      ((hw.mul ((hP.sub (hZ.const_mul 2)).sub continuous_const)).intervalIntegrable _ _)
      ((hw.mul (continuous_primeSignal η n)).intervalIntegrable _ _)
      (fun t ht ↦ mul_le_mul_of_nonneg_left (hle t ht) (weight_nonnegative t))
  have hleft : (∫ t in (0 : ℝ)..2 * π, weight t * (P t - 2 * Z t - E)) =
      cutoffPole η n - 2 * truncatedCutoffAverage η n H - E := by
    have hPole : IntervalIntegrable (fun t ↦ weight t * P t) volume 0 (2 * π) :=
      (hw.mul hP).intervalIntegrable _ _
    have hZeros : IntervalIntegrable (fun t ↦ 2 * (weight t * Z t)) volume 0 (2 * π) :=
      ((hw.mul hZ).const_mul 2).intervalIntegrable _ _
    have hError : IntervalIntegrable (fun t ↦ weight t * E) volume 0 (2 * π) :=
      (hw.mul_const E).intervalIntegrable _ _
    simp_rw [mul_sub, mul_left_comm (weight _) 2]
    calc
      _ = (∫ t in (0 : ℝ)..2 * π, weight t * P t - 2 * (weight t * Z t)) -
          (∫ t in (0 : ℝ)..2 * π, weight t * E) :=
        intervalIntegral.integral_sub (hPole.sub hZeros) hError
      _ = _ := by
        rw [intervalIntegral.integral_sub hPole hZeros, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_mul_const, weight_mass, one_mul]
        rfl
  rw [hleft] at hl
  have hright : (∫ t in (0 : ℝ)..2 * π, weight t * primeSignal η n t) =
      ∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m) := by
    simp only [primeSignal, mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro m _
      simp_rw [mul_left_comm (weight _) (primeWeight η n m),
        intervalIntegral.integral_const_mul, fullKernel]
    · intro m _
      exact (hw.mul ((continuous_kernel _).const_mul _)).intervalIntegrable _ _
  rw [hright] at hl
  exact hl.trans ((fullKernel_sum_le_interior η n hη.nonneg).trans
    (interior_sum_le_prime_mass hη.nonneg hη.le_one (by omega)
      (sum_vonMangoldt_nonprime_between_squares_le n)))

/-- The signed spectral test at every index past the checked prefix proves Legendre
under RH. Each height can be selected independently, and the proper-power budget
is the finite log-and-exponent sum. -/
theorem legendre_of_effective_cutoff (rh : RiemannHypothesis)
    (h : ∀ n : ℕ, 4096 < n → ∃ H : ℝ, 10 ≤ H ∧ 4 * π * height n ≤ H ∧
      2 * truncatedCutoffAverage effectiveBump n H + cutoffTailError effectiveBump n H +
        properPowerBound n < cutoffPole effectiveBump n) :
    LegendreConjecture := by
  apply legendre_of_prefix_and_tail legendreThrough_4096
  intro n hn
  obtain ⟨H,hH,hheight,hgap⟩ := h n hn
  have hm := effective_cutoff_prime_mass rh effectiveBump_smooth (by omega : 4 ≤ n) hH hheight
  by_contra hempty
  have he : emptyInterval n := hempty
  rw [he.primes_eq_empty, sum_empty, zero_div, add_zero] at hm
  linarith only [hm,hgap]

/-- A convenient numerical relaxation for the entire range past the checked prefix. -/
theorem properPowerBound_le_one_fiftieth {n : ℕ} (hn : 4096 ≤ n) :
    properPowerBound n ≤ 1 / 50 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact (div_le_iff₀ hn0).2 (by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using LocalVariance.power_budget hn)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeta_unit_count_156' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeta_unit_count_156

/-- info: 'LegendreConjecture.OneSidedZeros.truncatedCosine_error' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.truncatedCosine_error

/-- info: 'LegendreConjecture.OneSidedZeros.legendre_of_effective_cutoff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.legendre_of_effective_cutoff
