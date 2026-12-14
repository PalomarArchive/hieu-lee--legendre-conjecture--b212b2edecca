module

public import LegendreConjecture.SineStrips
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.PoissonSummation

/-! The exterior leakage bound for all integrable tests with the prescribed Fourier zeros. -/

public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Set
open scoped Convolution FourierTransform

private theorem fourier_rescale (g : ℝ → ℂ) {P : ℝ} (hP : 0 < P) (ξ : ℝ) :
    𝓕 (fun x ↦ g (P * x)) ξ = P⁻¹ • 𝓕 g (ξ / P) := by
  simp only [Real.fourier_real_eq_integral_exp_smul]
  rw [← abs_of_pos (inv_pos.mpr hP), ← Measure.integral_comp_mul_left]
  congr 1 with x
  congr 3
  field_simp

/-- Averaging over a moving interval gives a continuous function with a summable compact
majorant for its integer translates. -/
private theorem summable_norm_interval_averages {g : ℝ → ℂ} (hg : Integrable g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (A : C(ℝ, ℂ)) (hA : ∀ x, A x = ∫ t in (x + a)..(x + b), g t)
    (K : TopologicalSpace.Compacts ℝ) :
    Summable fun k : ℤ ↦ ‖(A.comp (ContinuousMap.addRight k)).restrict K‖ := by
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt r
  let J (k : ℤ) : ℝ := ∫ t in (k : ℝ)..(k + 1 : ℝ), ‖g t‖
  have hJ : Summable J := by simpa [J] using (hg.norm.hasSum_intervalIntegral 0).summable
  let M (k : ℤ) : ℝ := ∫ t in (k - N : ℝ)..(k + N + 1 : ℝ), ‖g t‖
  have hM (k : ℤ) : M k = ∑ j ∈ Finset.range (2 * N + 1), J (k - N + (j : ℤ)) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t ↦ ‖g t‖) (a := fun j ↦ (k : ℝ) - N + j) (n := 2 * N + 1)
      (fun _ _ ↦ hg.norm.intervalIntegrable)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero,
      add_zero] at h
    have hend : (k : ℝ) - N + (2 * N + 1) = (k : ℝ) + N + 1 := by ring
    rw [hend] at h
    change (∫ t in (k - N : ℝ)..(k + N + 1 : ℝ), ‖g t‖) = _
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    simp only [J, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    simp only [add_assoc]
  have hs : Summable M := by
    change Summable (fun k ↦ M k)
    simp_rw [hM]
    apply summable_sum
    intro j _
    simpa [Function.comp_def, add_assoc, sub_eq_add_neg] using
      ((Equiv.addRight (-(N : ℤ) + j)).summable_iff.mpr hJ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hs
  have hM0 : 0 ≤ M k :=
    intervalIntegral.integral_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (fun _ _ ↦ norm_nonneg _)
  rw [ContinuousMap.norm_le _ hM0]
  intro x
  have hx := hr x.2
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hx
  change ‖A (x.val + k)‖ ≤ M k
  rw [hA]
  exact (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
    (intervalIntegral.integral_mono_interval (by linarith [hx.1]) (by linarith)
      (by linarith [hx.2]) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hg.norm.intervalIntegrable)

private theorem sum_interval_averages_of_fourier_zeros {g : ℝ → ℂ} (hg : Integrable g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hz : ∀ k : ℤ, k ≠ 0 → 𝓕 g k = 0) :
    (∑' k : ℤ, ∫ t in ((k : ℝ) + a)..((k : ℝ) + b), g t) =
      (↑(b - a) : ℂ) * ∫ t, g t := by
  let box : ℝ → ℂ := (Icc (-b) (-a)).indicator (fun _ ↦ 1)
  have hbox : Integrable box := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let A : ℝ → ℂ := g ⋆[ContinuousLinearMap.mul ℂ ℂ] box
  have hA (x : ℝ) : A x = ∫ t in (x + a)..(x + b), g t := by
    dsimp only [A]
    rw [convolution_mul, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with t
    have hmem : x - t ∈ Icc (-b) (-a) ↔ t ∈ Icc (x + a) (x + b) := by
      simp only [mem_Icc]
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    simp [box, indicator_apply, hmem]
  have hc : Continuous A := by
    have hp (x : ℝ) :
        (∫ t in (0 : ℝ)..(x + b), g t) - (∫ t in (0 : ℝ)..(x + a), g t) =
          ∫ t in (x + a)..(x + b), g t :=
      intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable
    rw [show A = (fun x ↦ (∫ t in (0 : ℝ)..(x + b), g t) - (∫ t in (0 : ℝ)..(x + a), g t))
      from funext fun x ↦ (hA x).trans (hp x).symm]
    exact ((hg.continuous_primitive 0).comp (continuous_id.add continuous_const)).sub
      ((hg.continuous_primitive 0).comp (continuous_id.add continuous_const))
  let B : C(ℝ, ℂ) := ⟨A, hc⟩
  have hzero (k : ℤ) (hk : k ≠ 0) : 𝓕 A k = 0 := by
    dsimp only [A]
    rw [Real.fourier_mul_convolution_eq hg hbox, hz k hk, zero_mul]
  have hs : Summable (fun k : ℤ ↦ 𝓕 A k) :=
    summable_of_ne_finset_zero (s := {0}) (fun k hk ↦ hzero k (by simpa using hk))
  have hPoisson := Real.tsum_eq_tsum_fourier
    (summable_norm_interval_averages hg ha hab hb B hA) hs 0
  simp only [zero_add, ContinuousMap.coe_mk, B, hA] at hPoisson
  rw [hPoisson, tsum_eq_single (0 : ℤ) (fun k hk ↦ by simp [hzero k hk])]
  simp only [Int.cast_zero, fourier_zero, mul_one]
  dsimp only [A]
  rw [Real.fourier_mul_convolution_eq hg hbox]
  simp only [Real.fourier_real_eq_integral_exp_smul, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_smul]
  rw [show (∫ x, box x) = (↑(b - a) : ℂ) by
    dsimp only [box]
    rw [integral_indicator measurableSet_Icc, integral_const, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    simp [Complex.real_smul]
    ring]
  exact mul_comm _ _

private theorem hasSum_strip_integrals {P : ℝ} (hP : 2 < P) {g : ℝ → ℂ} (hg : Integrable g) :
    HasSum (fun k : ℤ ↦ ∫ t in (1 + k * P)..(P - 1 + k * P), g t)
      (∫ t in exteriorStrips P, g t) := by
  let s (k : ℤ) := Icc (1 + k * P) (P - 1 + k * P)
  have hdisj {i j : ℤ} (hij : i < j) : Disjoint (s i) (s j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have hstep : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    have hgap := mul_le_mul_of_nonneg_right hstep (by linarith : 0 ≤ P)
    change 1 + i * P ≤ x ∧ x ≤ P - 1 + i * P at hi
    change 1 + j * P ≤ x ∧ x ≤ P - 1 + j * P at hj
    linarith [hi.2, hj.1]
  have hd : Pairwise (Function.onFun Disjoint s) := fun _ _ hij ↦
    (lt_or_gt_of_ne hij).elim hdisj (fun hji ↦ (hdisj hji).symm)
  have horder (k : ℤ) : 1 + k * P ≤ P - 1 + k * P := by linarith
  simp_rw [intervalIntegral.integral_of_le (horder _), ← integral_Icc_eq_integral_Ioc]
  exact hasSum_integral_iUnion (s := s) (fun _ ↦ measurableSet_Icc) hd hg.integrableOn

/-- The nonzero lattice Fourier zeros determine the signed mass of the exterior strips. -/
theorem integral_exteriorStrips_of_fourier_zeros {P : ℝ} (hP : 2 < P)
    {f : ℝ → ℝ} (hf : Integrable f)
    (hz : ∀ k : ℤ, k ≠ 0 → 𝓕 (fun x ↦ (f x : ℂ)) ((k : ℝ) / P) = 0) :
    (∫ x in exteriorStrips P, f x) = (1 - 2 / P) * ∫ x, f x := by
  have hp : 0 < P := by linarith
  let g : ℝ → ℂ := fun x ↦ f x
  let G : ℝ → ℂ := fun x ↦ g (P * x)
  have hg : Integrable g := hf.ofReal
  have hG : Integrable G := hg.comp_mul_left' hp.ne'
  have ha : 0 ≤ 1 / P := by positivity
  have hab : 1 / P ≤ (P - 1) / P := (div_le_div_iff_of_pos_right hp).2 (by linarith)
  have hb : (P - 1) / P ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  have hzero (k : ℤ) (hk : k ≠ 0) : 𝓕 G k = 0 := by
    dsimp only [G]
    rw [fourier_rescale g hp, show 𝓕 g ((k : ℝ) / P) = 0 from hz k hk, smul_zero]
  have hs := sum_interval_averages_of_fourier_zeros hG ha hab hb hzero
  have hscale (k : ℤ) :
      (∫ t in ((k : ℝ) + 1 / P)..((k : ℝ) + (P - 1) / P), G t) =
        P⁻¹ • ∫ t in (1 + k * P)..(P - 1 + k * P), g t := by
    dsimp only [G]
    rw [intervalIntegral.integral_comp_mul_left _ hp.ne']
    congr 2 <;> (field_simp; ring)
  simp_rw [hscale] at hs
  dsimp only [G] at hs
  rw [tsum_const_smul'', (hasSum_strip_integrals hP hg).tsum_eq,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp)] at hs
  have he := congrArg Complex.re hs
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, g, integral_complex_ofReal] at he
  have hout := mul_left_cancel₀ (inv_ne_zero hp.ne') (show
      P⁻¹ * (∫ x in exteriorStrips P, f x) =
        P⁻¹ * (((P - 1) / P - 1 / P) * ∫ x, f x) by
    simpa only [mul_left_comm] using he)
  rw [hout]
  field_simp
  ring

/-- The exterior integral of the positive part is bounded below by the signed strip mass. -/
theorem exterior_leakage_ge_of_fourier_zeros {P : ℝ} (hP : 2 < P)
    {f : ℝ → ℝ} (hf : Integrable f)
    (hz : ∀ k : ℤ, k ≠ 0 → 𝓕 (fun x ↦ (f x : ℂ)) ((k : ℝ) / P) = 0) :
    (1 - 2 / P) * (∫ x, f x) ≤ ∫ x in {x : ℝ | 1 < |x|}, max (f x) 0 := by
  rw [← integral_exteriorStrips_of_fourier_zeros hP hf hz, ← setIntegral_congr_set exterior_ae_eq]
  exact (integral_mono hf.integrableOn hf.pos_part.integrableOn fun _ ↦ le_max_left _ _).trans
    (setIntegral_mono_set hf.pos_part.integrableOn (ae_of_all _ fun _ ↦ le_max_right _ _)
      (ae_of_all _ (exteriorStrips_subset (by linarith))))

private theorem lattice_fourier_zeros_of_bandlimit {P : ℝ} (hP : 0 < P)
    {f : ℝ → ℝ} (hf : Integrable f)
    (hband : ∀ ξ : ℝ, 1 / P < |ξ| → 𝓕 (fun x ↦ (f x : ℂ)) ξ = 0)
    (k : ℤ) (hk : k ≠ 0) : 𝓕 (fun x ↦ (f x : ℂ)) ((k : ℝ) / P) = 0 := by
  let F := 𝓕 (fun x ↦ (f x : ℂ))
  have hc : Continuous F :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf.ofReal
  have hclosed : IsClosed {ξ | F ξ = 0} := isClosed_eq hc continuous_const
  have hright : Ici (1 / P) ⊆ {ξ | F ξ = 0} := by
    rw [← closure_Ioi]
    exact closure_minimal (fun ξ hξ ↦ hband ξ (hξ.trans_le (le_abs_self ξ))) hclosed
  have hleft : Iic (-(1 / P)) ⊆ {ξ | F ξ = 0} := by
    rw [← closure_Iio]
    apply closure_minimal _ hclosed
    intro ξ hξ
    exact hband ξ ((show 1 / P < -ξ by linarith [show ξ < -(1 / P) from hξ]).trans_le
      (neg_le_abs ξ))
  have habs : 1 / P ≤ |(k : ℝ) / P| := by
    rw [abs_div, abs_of_pos hP]
    apply div_le_div_of_nonneg_right _ hP.le
    exact_mod_cast Int.one_le_abs hk
  by_cases hnonneg : 0 ≤ (k : ℝ) / P
  · exact hright (by simpa [abs_of_nonneg hnonneg] using habs)
  · rw [abs_of_nonpos (le_of_not_ge hnonneg)] at habs
    exact hleft (show (k : ℝ) / P ≤ -(1 / P) by linarith)

/-- The signed mass identity for Fourier bandwidth at most `1 / P`, including its endpoints. -/
theorem integral_exteriorStrips_of_bandlimit {P : ℝ} (hP : 2 < P)
    {f : ℝ → ℝ} (hf : Integrable f)
    (hband : ∀ ξ : ℝ, 1 / P < |ξ| → 𝓕 (fun x ↦ (f x : ℂ)) ξ = 0) :
    (∫ x in exteriorStrips P, f x) = (1 - 2 / P) * ∫ x, f x :=
  integral_exteriorStrips_of_fourier_zeros hP hf
    (lattice_fourier_zeros_of_bandlimit (by linarith) hf hband)

/-- The exterior leakage bound for every integrable test of Fourier bandwidth at most `1 / P`. -/
theorem exterior_leakage_ge_of_bandlimit {P : ℝ} (hP : 2 < P)
    {f : ℝ → ℝ} (hf : Integrable f)
    (hband : ∀ ξ : ℝ, 1 / P < |ξ| → 𝓕 (fun x ↦ (f x : ℂ)) ξ = 0) :
    (1 - 2 / P) * (∫ x, f x) ≤ ∫ x in {x : ℝ | 1 < |x|}, max (f x) 0 :=
  exterior_leakage_ge_of_fourier_zeros hP hf
    (lattice_fourier_zeros_of_bandlimit (by linarith) hf hband)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.integral_exteriorStrips_of_fourier_zeros' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_exteriorStrips_of_fourier_zeros

/-- info: 'LegendreConjecture.OneSidedZeros.exterior_leakage_ge_of_fourier_zeros' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exterior_leakage_ge_of_fourier_zeros

/-- info: 'LegendreConjecture.OneSidedZeros.integral_exteriorStrips_of_bandlimit' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_exteriorStrips_of_bandlimit

/-- info: 'LegendreConjecture.OneSidedZeros.exterior_leakage_ge_of_bandlimit' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exterior_leakage_ge_of_bandlimit
