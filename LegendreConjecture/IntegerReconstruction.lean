module

public import LegendreConjecture.SamplingTruncation
public import LegendreConjecture.SamplingFourier
public import LegendreConjecture.GuinandWeil
public import LegendreConjecture.SamplingLeakage
public import LegendreConjecture.ExceptionalTransfer
import LegendreConjecture.ReflectedZeros
import LegendreConjecture.TrivialMultiplicity
import LegendreConjecture.ZetaHalfValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer-centered tests in Guinand–Weil and finite critical-line reconstruction. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.IntegerSampling

open ArithmeticFunction (vonMangoldt)
open Filter Finset LegendreConjecture.OneSidedZeros MeasureTheory Real
open scoped ContDiff FourierTransform

def integerTest (η : ℝ → ℝ) (a : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  sqrt m * (η (x - log m) * samplingKernel a (m * (x - log m)))

def integerTestTerms (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (3 * m)).filter fun k ↦ |log ((k : ℝ) / m)| ≤ 1

private theorem integerTest_smooth {η : ℝ → ℝ} (hη : SmoothBump η) (a : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (integerTest η a m) := by
  have h := hη.smooth
  have hf := samplingKernel_smooth a
  unfold integerTest
  fun_prop

private theorem integerTest_zero {η : ℝ → ℝ} (hη : SmoothBump η) {a : ℝ} {m : ℕ} {x : ℝ}
    (hx : 1 ≤ |x - log m|) : integerTest η a m x = 0 := by
  simp [integerTest, hη.support _ hx]

private theorem integerTest_compact {η : ℝ → ℝ} (hη : SmoothBump η) (a : ℝ) (m : ℕ) :
    HasCompactSupport (integerTest η a m) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := log m - 1) (b := log m + 1))
  intro x hx
  exact integerTest_zero hη (le_of_not_gt fun h ↦ hx
    ⟨by linarith only [(abs_lt.mp h).1], by linarith only [(abs_lt.mp h).2]⟩)

private theorem one_lt_log_of_three_le {m : ℕ} (hm : 3 ≤ m) : 1 < log (m : ℝ) :=
  (lt_log_iff_exp_lt (by positivity : 0 < (m : ℝ))).2
    (exp_one_lt_three.trans_le (by exact_mod_cast hm))

private theorem integerTest_pos_axis {η : ℝ → ℝ} (hη : SmoothBump η) {a : ℝ} {m : ℕ}
    (hm : 3 ≤ m) (x : ℝ) (hx : x ≤ 0) : integerTest η a m x = 0 :=
  integerTest_zero hη ((show 1 ≤ -(x - log m) by linarith [one_lt_log_of_three_le hm]).trans
    (neg_le_abs _))

private theorem integerTest_prime_sum {η : ℝ → ℝ} (hη : SmoothBump η) {a : ℝ} {m : ℕ}
    (hm : 3 ≤ m) :
    (∑' k : ℕ, vonMangoldt k / sqrt k * integerTest η a m (log k)) =
      arithmeticSample (integerTestTerms m) (fun k ↦ η (log ((k : ℝ) / m))) m a := by
  have hm₀ : 0 < (m : ℝ) := by positivity
  rw [tsum_eq_sum (s := integerTestTerms m)]
  · rw [arithmeticSample]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk₀ : 0 < (k : ℝ) :=
      Nat.cast_pos.mpr ((mem_Icc.mp (mem_filter.mp hk).1).1)
    rw [integerTest, log_div hk₀.ne' hm₀.ne', samplingKernel, sieveOffset]
    rw [log_div hk₀.ne' hm₀.ne']
    ring
  · intro k hk
    by_cases hk₀ : k = 0
    · simp [hk₀]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk₀
    have hkR : 0 < (k : ℝ) := by positivity
    have hlarge : 1 ≤ |log ((k : ℝ) / m)| := by
      by_contra! h
      refine hk (mem_filter.mpr ⟨mem_Icc.mpr ⟨hkpos, ?_⟩, h.le⟩)
      by_contra! h'
      have hlt := (log_lt_iff_lt_exp (div_pos hkR hm₀)).mp ((abs_lt.mp h).2)
      have hcast : 3 * (m : ℝ) < k := by exact_mod_cast h'
      have := (div_lt_iff₀ hm₀).mp (hlt.trans exp_one_lt_three)
      linarith
    rw [log_div hkR.ne' hm₀.ne'] at hlarge
    rw [integerTest_zero hη hlarge, mul_zero]

theorem integerTest_leakage {η : ℝ → ℝ} (hη : SmoothBump η) {a : ℝ} (ha : 0 < a) {m : ℕ}
    (hm : 3 ≤ m) :
    |(∑' k : ℕ, vonMangoldt k / sqrt k * integerTest η a m (log k)) - vonMangoldt m| ≤
      128 * log m / (m * a^4) := by
  have hmR : 0 < (m : ℝ) := by positivity
  rw [integerTest_prime_sum hη hm]
  refine arithmeticSample_error hm ha ?_ (fun k hk ↦ ?_) ?_ (fun k _ ↦ ?_)
  · apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [hmR.ne']
  · obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact ⟨(mem_Icc.mp h₁).1,h₂⟩
  · simpa [hmR.ne'] using hη.center
  · rw [abs_of_nonneg (hη.nonneg _)]
    apply hη.le_one

theorem integer_guinand_weil (η : ℝ → ℝ) (hη : SmoothBump η) (a : ℝ) {m : ℕ} (hm : 3 ≤ m) :
    HasSum (realResidue (logTransform (integerTest η a m)))
      (arithmeticSample (integerTestTerms m) (fun k ↦ η (log ((k : ℝ) / m))) m a) := by
  rw [← integerTest_prime_sum hη hm]
  exact guinand_weil (integerTest_smooth hη a m) (integerTest_compact hη a m)
    (integerTest_pos_axis hη hm)

private def trivialSamplePoint (k : ℕ) : ℂ := -2 * ((k : ℂ) + 1)

private theorem trivialSamplePoint_injective : Function.Injective trivialSamplePoint := by
  intro k j h
  unfold trivialSamplePoint at h
  exact_mod_cast add_right_cancel (mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h)

private theorem sampling_critical (rh : RiemannHypothesis) {z : ℂ}
    (hz : riemannZeta z = 0) (ht : z ∉ Set.range trivialSamplePoint) :
    z.re = 1 / 2 ∧ z.im ≠ 0 := by
  have hr := rh z hz (fun ⟨k,hk⟩ ↦ ht ⟨k,hk.symm⟩)
    (by rintro rfl; exact riemannZeta_one_ne_zero hz)
  refine ⟨hr, fun hi ↦ zeta_half_ne_zero ?_⟩
  rwa [show (1 / 2 : ℂ) = z by apply Complex.ext <;> norm_num [hr, hi]]

private theorem sampling_critical_nonreal (rh : RiemannHypothesis) {z : ℂ}
    (hz : riemannZeta z = 0) (hi : z.im ≠ 0) : z.re = 1 / 2 := by
  refine (sampling_critical rh hz ?_).1
  rintro ⟨k,rfl⟩
  simp [trivialSamplePoint] at hi

private theorem transform_re {F : ℝ → ℝ} (hc : Continuous F) (hs : HasCompactSupport F) (z : ℂ) :
    (logTransform F z).re =
      ∫ v : ℝ, F v * (exp ((z.re - 1/2) * v) * cos (z.im * v)) := by
  let G (v : ℝ) := Complex.exp ((z - 1 / 2) * v) * F v
  have hg : Continuous G := by unfold G; fun_prop
  have hi : Integrable G := hg.integrable_of_hasCompactSupport
    ((hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left)
  rw [show (logTransform F z).re = _ from (integral_re hi).symm]
  apply integral_congr_ae
  exact ae_of_all _ fun v ↦ by
    have hh : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
    simp [G, hh, Complex.mul_re, Complex.mul_im, Complex.exp_re, mul_comm]

private theorem transform_re_reflected (rh : RiemannHypothesis) {F : ℝ → ℝ}
    (hc : Continuous F) (hs : HasCompactSupport F) {z : ℂ} (hz : riemannZeta z = 0)
    (hi : z.im ≠ 0) : (logTransform F (1 - z)).re = (logTransform F z).re := by
  have hr := sampling_critical_nonreal rh hz hi
  have hr' : (1 - z).re = 1 / 2 := by simp [hr]; norm_num
  simp [transform_re hc hs, hr, hr', neg_mul]

open scoped Classical in
private theorem integer_residue_sum (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η)
    {a : ℝ} {m : ℕ} {T Z : ℝ}
    (hT : HasSum (fun k : ℕ ↦ (logTransform (integerTest η a m) (trivialSamplePoint k)).re) T)
    (hZ : HasSum (fun z : ℂ ↦ if riemannZeta z = 0 ∧ 0 < z.im then
      zeroMass z * (logTransform (integerTest η a m) z).re else 0) Z) :
    HasSum (realResidue (logTransform (integerTest η a m)))
      ((logTransform (integerTest η a m) 1).re - T - 2 * Z) := by
  let W := logTransform (integerTest η a m)
  let A (z : ℂ) := if z ∈ Set.range trivialSamplePoint then (W z).re else 0
  let U (z : ℂ) := if riemannZeta z = 0 ∧ 0 < z.im then zeroMass z * (W z).re else 0
  let σ : ℂ ≃ ℂ := ⟨fun z ↦ 1 - z, fun z ↦ 1 - z,
    fun z ↦ sub_sub_cancel 1 z, fun z ↦ sub_sub_cancel 1 z⟩
  have ha : HasSum A T := by
    apply (trivialSamplePoint_injective.hasSum_iff (fun z hz ↦ ite_eq_right hz)).mp
    have he : A ∘ trivialSamplePoint = fun k ↦ (W (trivialSamplePoint k)).re := by
      ext k
      exact ite_eq_left ⟨k,rfl⟩
    rw [he]
    exact hT
  have hu : HasSum U Z := hZ
  have hp := hasSum_ite_eq (1 : ℂ) (W 1).re
  have hsum := (hp.sub ha).sub (hu.add ((σ.hasSum_iff).mpr hu))
  rw [← two_mul] at hsum
  refine hsum.congr_fun fun z ↦ ?_
  symm
  change (if z = 1 then (W 1).re else 0) - A z - (U z + U (1 - z)) = realResidue W z
  by_cases htr : z ∈ Set.range trivialSamplePoint
  · obtain ⟨k,rfl⟩ := htr
    have hne : trivialSamplePoint k ≠ 1 := by
      intro he
      have h := congrArg Complex.re he
      simp [trivialSamplePoint] at h
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hzero : riemannZeta (trivialSamplePoint k) = 0 := riemannZeta_neg_two_mul_nat_add_one k
    have hmult : analyticOrderNatAt riemannZeta (trivialSamplePoint k) = 1 := trivial_multiplicity k
    have him : (trivialSamplePoint k).im = 0 := by simp [trivialSamplePoint]
    simp [realResidue, A, U, hne, him, hzero, hmult]
  rw [show A z = 0 from ite_eq_right htr]
  by_cases hz : riemannZeta z = 0
  · have hne : z ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
    obtain ⟨_,hi⟩ := sampling_critical rh hz htr
    rw [ite_eq_right hne, realResidue, ite_eq_right hne, ite_eq_left hz]
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · obtain ⟨hz',ho⟩ := reflected_zero hz hi
      have him : 0 < (1 - z).im := by simpa
      have he : (W (1-z)).re = (W z).re :=
        transform_re_reflected rh (integerTest_smooth hη a m).continuous
          (integerTest_compact hη a m) hz hi
      have hU : U z = 0 := ite_eq_right (fun hp ↦ (not_lt_of_ge hneg.le) hp.2)
      have hU' : U (1 - z) = zeroMass (1 - z) * (W (1 - z)).re := ite_eq_left ⟨hz',him⟩
      rw [hU, hU', he, zeroMass, ho]
      ring
    · have hn : ¬ 0 < (1 - z).im := by simpa using (not_lt_of_ge hpos.le : ¬ z.im < 0)
      have hU : U (1 - z) = 0 := ite_eq_right (fun hp ↦ hn hp.2)
      have hU' : U z = zeroMass z * (W z).re := ite_eq_left ⟨hz,hpos⟩
      rw [hU, hU', zeroMass]
      ring
  · have hu' : U (1-z) = 0 := by
      unfold U
      apply ite_eq_right
      intro h
      exact hz (by simpa using (reflected_zero h.1 h.2.ne').1)
    rw [hu', show U z = 0 by simp [U, hz]]
    by_cases h1 : z = 1 <;> simp [realResidue, h1, hz]


/-- The critical-line statistic using each distinct zero with its analytic multiplicity. -/
def reconstructedSample (m : ℕ) (a : ℝ) : ℝ :=
  1 - 2 * (∑ z ∈ positiveZeros ((π + 4 * a) * m),
    zeroMass z * (samplingWeight a (z.im / m) * cos (z.im * log m) / sqrt m))

/-- An estimate on localization of the real transform at one critical-line point. -/
def SamplingCriticalLocalization (η : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (m : ℕ), 6 ≤ m → ∀ t : ℝ, 0 < t →
    |(logTransform (integerTest η a m) (1/2 + (t : ℂ) * Complex.I)).re -
      samplingWeight a (t / m) * cos (t * log m) / sqrt m| ≤
      A / (m : ℝ)^2 / (1 + t / m)^3

private theorem integer_trivial_term_bound {η : ℝ → ℝ} (hη : SmoothBump η)
    {a : ℝ} {m : ℕ} (hm : 6 ≤ m) (k : ℕ) :
    |(logTransform (integerTest η a m) (trivialSamplePoint k)).re| ≤
      2 * (m : ℝ) * ((3 / (m : ℝ))^2)^(k+1) := by
  let W := logTransform (integerTest η a m)
  let q := (3 / (m : ℝ))^2
  change |(W (trivialSamplePoint k)).re| ≤ 2 * (m : ℝ) * q^(k+1)
  have hm₀ : 0 < (m : ℝ) := by positivity
  have hm₆ : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt : sqrt (m : ℝ) ≤ m := sqrt_le_self_iff.mpr (.inr (by linarith))
  let L := log (m : ℝ)
  let F (v : ℝ) := integerTest η a m v *
    exp ((-2 * ((k : ℝ) + 1) - 1/2) * v)
  have he : (W (trivialSamplePoint k)).re = ∫ v, F v := by
    have hr : (trivialSamplePoint k).re = -2 * ((k : ℝ) + 1) := by
      norm_num [trivialSamplePoint, Complex.mul_re]
    have hi : (trivialSamplePoint k).im = 0 := by simp [trivialSamplePoint]
    change (logTransform (integerTest η a m) (trivialSamplePoint k)).re = _
    rw [transform_re (integerTest_smooth hη a m).continuous
      (integerTest_compact hη a m), hr, hi]
    simp only [F, zero_mul, cos_zero, mul_one]
  rw [he, ← Real.norm_eq_abs]
  have hrange : L - 1 ≤ L + 1 := by linarith
  have hrestrict : (∫ v, F v) = ∫ v in L - 1..L + 1, F v := by
    rw [intervalIntegral.integral_of_le hrange]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hdist : 1 ≤ |x - L| := le_of_not_gt fun h ↦ hx
      ⟨by linarith only [(abs_lt.mp h).1], by linarith only [(abs_lt.mp h).2]⟩
    change integerTest η a m x * _ = 0
    rw [integerTest_zero hη hdist, zero_mul]
  rw [hrestrict]
  calc
    _ ≤ ((m : ℝ) * q ^ (k + 1)) * |(L + 1) - (L - 1)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le hrange] at hx
      have hx₀ : 0 ≤ x := by linarith only [hx.1, one_lt_log_of_three_le (show 3 ≤ m by omega)]
      have hneg : exp (-x) ≤ 3 / m := by
        calc
          _ ≤ exp (-(L - 1)) := exp_le_exp.mpr (by linarith [hx.1])
          _ = exp 1 / m := by
            rw [show -(L - 1) = 1 + - L by ring, exp_add, exp_neg,
              show exp L = (m : ℝ) from exp_log hm₀, div_eq_mul_inv]
          _ ≤ _ := div_le_div_of_nonneg_right exp_one_lt_three.le hm₀.le
      have hexp : exp ((-2 * ((k : ℝ) + 1) - 1/2) * x) ≤ q ^ (k + 1) := by
        calc
          _ ≤ exp (((k : ℝ) + 1) * (2 * -x)) := exp_le_exp.mpr (by linarith)
          _ = (exp (-x)^2) ^ (k + 1) := by
            rw [← exp_nat_mul, ← exp_nat_mul]
            congr 1
            push_cast
            ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (exp_pos _).le hneg 2) _
      have hf : |integerTest η a m x| ≤ m := by
        rw [integerTest, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_mul,
          abs_of_nonneg (hη.nonneg _)]
        calc
          _ ≤ sqrt m * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hη.le_one _) (abs_samplingKernel_le_one _ _) (abs_nonneg _) zero_le_one)
            (sqrt_nonneg _)
          _ ≤ _ := by simpa using hsqrt
      rw [Real.norm_eq_abs]
      change |integerTest η a m x * exp ((-2 * ((k : ℝ) + 1) - 1/2) * x)| ≤ _
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul hf hexp (exp_pos _).le hm₀.le
    _ = _ := by rw [show L + 1 - (L - 1) = 2 by ring, abs_of_pos zero_lt_two]; ring

private theorem integer_trivial_bound {η : ℝ → ℝ} (hη : SmoothBump η)
    {a : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    ∃ T : ℝ, HasSum (fun k : ℕ ↦ (logTransform (integerTest η a m) (trivialSamplePoint k)).re) T ∧
      |T| ≤ 24 / (m : ℝ) := by
  let W := logTransform (integerTest η a m)
  let q := (3 / (m : ℝ))^2
  have hm₀ : 0 < (m : ℝ) := by positivity
  have hm₆ : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 / 4 := by
    dsimp [q]
    have h := (div_le_iff₀ hm₀).mpr (by linarith : (3 : ℝ) ≤ (1/2) * m)
    calc
      _ ≤ (1 / 2 : ℝ)^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = _ := by norm_num
  let F (k : ℕ) : ℝ := (W (trivialSamplePoint k)).re
  have hterm (k : ℕ) : ‖F k‖ ≤ 2 * (m : ℝ) * q^(k+1) := by
    rw [Real.norm_eq_abs]
    exact integer_trivial_term_bound hη hm k
  have hqnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq]; linarith
  have hmajor : HasSum (fun k : ℕ ↦ 2 * (m : ℝ) * q^(k+1))
      (2 * (m : ℝ) * q * (1 - q)⁻¹) := by
    refine ((hasSum_geometric_of_norm_lt_one hqnorm).mul_left (2 * (m : ℝ) * q)).congr_fun ?_
    intro k
    rw [pow_succ']
    ring
  have hs : Summable F := hmajor.summable.of_norm_bounded hterm
  refine ⟨∑' k, F k,hs.hasSum,?_⟩
  have hnorm := tsum_of_norm_bounded hmajor hterm
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  have hqeq : 2 * (m : ℝ) * q = 18 / m := by
    dsimp [q]
    field_simp
    ring
  have hd : 0 < 1 - q := by linarith
  rw [hqeq, ← div_eq_mul_inv]
  apply (div_le_iff₀ hd).2
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hm₀.le
  linarith

open scoped Classical in
private theorem integer_sample_critical_sum {η : ℝ → ℝ} {a : ℝ}
    (rh : RiemannHypothesis) (hweight : ∀ y, π + 4 * a < y → samplingWeight a y = 0)
    (hlocal : SamplingCriticalLocalization η a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), 6 ≤ m → ∃ Z : ℝ,
    HasSum (fun z : ℂ ↦ if riemannZeta z = 0 ∧ 0 < z.im then
      zeroMass z * (logTransform (integerTest η a m) z).re else 0) Z ∧
      |Z - (∑ z ∈ positiveZeros ((π + 4 * a) * m),
        zeroMass z * (samplingWeight a (z.im / m) * cos (z.im * log m) / sqrt m))| ≤
      C * log ((m : ℝ) + 10) / m := by
  obtain ⟨A,hA,hpoint⟩ := hlocal
  obtain ⟨C,hC,hsum⟩ := sampling_zero_error_sum
  refine ⟨C * A,by positivity,?_⟩
  intro m hm
  let U (z : ℂ) := samplingWeight a (z.im / m) * cos (z.im * log m) / sqrt m
  let V (z : ℂ) := (logTransform (integerTest η a m) z).re
  let E (z : ℂ) := V z - U z
  let S := positiveZeros ((π + 4 * a) * m)
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hm₁
  have herr (z : ℂ) (hz : riemannZeta z = 0) (hi : 0 < z.im) :
      |E z| ≤ A / (m : ℝ)^2 / (1 + z.im / m)^3 := by
    have hr := sampling_critical_nonreal rh hz hi.ne'
    have he : (1/2 : ℂ) + (z.im : ℂ) * Complex.I = z := by
      apply Complex.ext
      · norm_num [Complex.mul_re, hr]
      · norm_num [Complex.mul_im]
    simpa only [E, V, U, he] using hpoint m hm z.im hi
  obtain ⟨hs,herrsum⟩ := hsum hm₁ hA herr
  let e (z : ℂ) := if riemannZeta z = 0 ∧ 0 < z.im then zeroMass z * E z else 0
  have hb : HasSum (fun z : ℂ ↦ if z ∈ S then zeroMass z * U z else 0)
      (∑ z ∈ S, zeroMass z * U z) := by
    have he : (∑ z ∈ S, if z ∈ S then zeroMass z * U z else 0) =
        ∑ z ∈ S, zeroMass z * U z :=
      sum_congr rfl fun z hz ↦ ite_eq_left hz
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun z hz ↦ ite_eq_right hz
  refine ⟨(∑' z : ℂ, e z) + (∑ z ∈ S, zeroMass z * U z), ?_, ?_⟩
  · refine (hs.hasSum.add hb).congr_fun fun z ↦ ?_
    by_cases hp : riemannZeta z = 0 ∧ 0 < z.im
    · simp only [ite_eq_left hp]
      by_cases hz : z ∈ S
      · rw [ite_eq_left hz]
        dsimp [E]
        ring
      · have ht : ¬ z.im ≤ (π + 4 * a) * m := fun hh ↦ hz (mem_positiveZeros.mpr ⟨hp.1,hp.2,hh⟩)
        have hy := hweight _ ((lt_div_iff₀ hm₀).mpr (lt_of_not_ge ht))
        simp [hz, E, U, V, hy]
    · have hn : z ∉ S := fun h ↦ hp ⟨(mem_positiveZeros.mp h).1,(mem_positiveZeros.mp h).2.1⟩
      simp only [ite_eq_right hp, ite_eq_right hn, zero_add]
  · change |(∑' z : ℂ, e z) + (∑ z ∈ S, zeroMass z * U z) -
        (∑ z ∈ S, zeroMass z * U z)| ≤ _
    rwa [add_sub_cancel_right]

private theorem pole_profile_linear {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |η x * exp (x / 2) - 1| ≤ B * |x| := by
  let g (x : ℝ) := η x * exp (x / 2)
  have hg : ContDiff ℝ ∞ g := hη.smooth.mul (by fun_prop)
  have hderiv : Continuous (fun x ↦ ‖deriv g x‖) :=
    (hg.continuous_deriv (by simp)).norm
  obtain ⟨U,hU⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image
    hderiv.continuousOn
  let B := max U 1
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨B, zero_le_one.trans hB, ?_⟩
  have h0 : g 0 = 1 := by simp [g, hη.center]
  intro x
  by_cases hx : |x| ≤ 1
  · have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := g) (C := B)
      (fun y _ ↦ hg.differentiable (by simp) |>.differentiableAt)
      (fun y hy ↦ (hU (Set.mem_image_of_mem _ hy)).trans (le_max_left _ _))
      (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) (abs_le.mp hx)
    rw [h0] at h
    simpa only [g, sub_zero, Real.norm_eq_abs] using h
  · have hgt : 1 < |x| := lt_of_not_ge hx
    rw [hη.support x hgt.le, zero_mul]
    simpa using hB.trans (le_mul_of_one_le_right (zero_le_one.trans hB) hgt.le)

private theorem integer_pole_scaled {η : ℝ → ℝ} (hη : SmoothBump η)
    {a : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (logTransform (integerTest η a m) 1).re =
      ∫ v : ℝ, (η (v / m) * exp ((v / m) / 2)) * samplingKernel a v := by
  have hm₀ : 0 < (m : ℝ) := by positivity
  let L := log (m : ℝ)
  let G (v : ℝ) := (η (v / m) * exp ((v / m) / 2)) * samplingKernel a v
  let F (x : ℝ) := integerTest η a m x * (exp (((1 : ℝ) - 1/2) * x) * cos (0 * x))
  have hroot : exp (L / 2) = sqrt m := by
    rw [show L / 2 = log (sqrt m) from (log_sqrt hm₀.le).symm, exp_log (sqrt_pos.mpr hm₀)]
  rw [transform_re (integerTest_smooth hη a m).continuous (integerTest_compact hη a m)]
  change ∫ x, F x = ∫ v, G v
  rw [← integral_add_left_eq_self (f := F) L]
  have he (x : ℝ) : F (L + x) = (m : ℝ) * G ((m : ℝ) * x) := by
    change integerTest η a m (L + x) * (exp ((1 - 1 / 2) * (L + x)) * cos (0 * (L + x))) = _
    rw [integerTest, show L + x - log m = x by dsimp [L]; ring,
      zero_mul, cos_zero, mul_one, show (1 - 1/2 : ℝ) * (L + x) = L / 2 + x / 2 by ring,
      exp_add, hroot]
    unfold G
    rw [mul_div_cancel_left₀ _ hm₀.ne']
    calc
      _ = (sqrt m * sqrt m) * (η x * exp (x / 2) * samplingKernel a (m * x)) := by ring
      _ = _ := by rw [mul_self_sqrt hm₀.le]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hm₀), ← mul_assoc, mul_inv_cancel₀ hm₀.ne', one_mul]

theorem integer_pole_error {η : ℝ → ℝ} (hη : SmoothBump η) {a : ℝ}
    (ha : 0 < a) (ha' : 4 * a < π) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (m : ℕ), 6 ≤ m →
      |(logTransform (integerTest η a m) 1).re - 1| ≤ P / (m : ℝ) := by
  obtain ⟨B,hB,hprofile⟩ := pole_profile_linear hη
  have hmoment := samplingKernel_first_moment ha
  have hnorm : 0 ≤ ∫ v : ℝ, |v| * |samplingKernel a v| :=
    integral_nonneg fun _ ↦ by positivity
  have hk : Integrable (samplingKernel a) := (samplingKernel_integrable ha).re
  refine ⟨B * (∫ v : ℝ, |v| * |samplingKernel a v|), by positivity, ?_⟩
  intro m hm
  have hm₀ : 0 < (m : ℝ) := by positivity
  let g (v : ℝ) := η (v / m) * exp ((v / m) / 2) * samplingKernel a v
  have hg : Integrable g := by
    have hc : Continuous g := by
      have h := hη.smooth.continuous
      have hf := (samplingKernel_smooth a).continuous
      unfold g
      fun_prop
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_Icc (a := -(m : ℝ)) (b := m)) fun v hv ↦ ?_)
    have hv' : (m : ℝ) < |v| := lt_of_not_ge fun h ↦ hv (abs_le.mp h)
    have h := hη.support (v / m) (by
      rw [abs_div, abs_of_pos hm₀, le_div_iff₀ hm₀, one_mul]
      exact hv'.le)
    simp [g,h]
  have hone : (∫ v : ℝ, samplingKernel a v) = 1 := by
    rw [← samplingWeight_at_zero ha]
    exact samplingWeight_one ha (by simpa using sub_pos.mpr ha')
  rw [integer_pole_scaled hη hm, ← hone]
  change |(∫ v, g v) - (∫ v, samplingKernel a v)| ≤ _
  rw [← integral_sub hg hk]
  calc
    _ ≤ ∫ v : ℝ, |g v - samplingKernel a v| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun v ↦ g v - samplingKernel a v)
    _ ≤ ∫ v : ℝ, (B / (m : ℝ)) * (|v| * |samplingKernel a v|) := by
      refine integral_mono (hg.sub hk).abs (hmoment.const_mul _) fun v ↦ ?_
      rw [show g v - samplingKernel a v =
        (η (v / m) * exp ((v / m) / 2) - 1) * samplingKernel a v by unfold g; ring, abs_mul]
      calc
        _ ≤ (B * |v / m|) * |samplingKernel a v| :=
          mul_le_mul_of_nonneg_right (hprofile _) (abs_nonneg _)
        _ = _ := by rw [abs_div, abs_of_pos hm₀]; ring
    _ = _ := by rw [integral_const_mul]; ring

private theorem log_add_ten_le_three_log {m : ℕ} (hm : 6 ≤ m) :
    log ((m : ℝ) + 10) ≤ 3 * log (m : ℝ) := by
  have hm₆ : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ : 0 ≤ (m : ℝ) - 1 := by linarith
  have hsq : (m : ℝ) ≤ (m : ℝ)^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg m) hm₁]
  have hcu : (m : ℝ)^2 ≤ (m : ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) hm₁]
  calc
    _ ≤ log ((m : ℝ)^3) := by
      apply log_le_log (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) - 6 by linarith)
        (show 0 ≤ (m : ℝ) + 3 by positivity)]
    _ = _ := by rw [log_pow]; norm_num

/-- Combining single-test analytic estimates with Guinand–Weil and the arithmetic leakage bound. -/
theorem reconstruction_error_of_localization (rh : RiemannHypothesis) {η : ℝ → ℝ}
    (hη : SmoothBump η) {a : ℝ} (ha : 0 < a)
    (ha' : 4 * a < π) (hlocal : SamplingCriticalLocalization η a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 6 ≤ m →
      |reconstructedSample m a - vonMangoldt m| ≤ C * log m / m := by
  obtain ⟨P,hP,hp⟩ := integer_pole_error hη ha ha'
  have hw (y : ℝ) (hy : π + 4 * a < y) : samplingWeight a y = 0 :=
    samplingWeight_zero ha (hy.trans_le (le_abs_self _))
  obtain ⟨D,hD,hzeros⟩ := integer_sample_critical_sum rh hw hlocal
  refine ⟨P + 24 + 6 * D + 128 / a^4, by positivity, ?_⟩
  intro m hm
  have hm₀ : 0 < (m : ℝ) := by positivity
  have hlog : 1 ≤ log (m : ℝ) := (one_lt_log_of_three_le (show 3 ≤ m by omega)).le
  obtain ⟨T,hT,ht⟩ := integer_trivial_bound hη hm
  obtain ⟨Z,hZ,hz⟩ := hzeros m hm
  let A := arithmeticSample (integerTestTerms m) (fun k ↦ η (log ((k : ℝ) / m))) m a
  let W := (logTransform (integerTest η a m) 1).re
  let F := ∑ z ∈ positiveZeros ((π + 4 * a) * m),
    zeroMass z * (samplingWeight a (z.im / m) * cos (z.im * log m) / sqrt m)
  have hformula : A = W - T - 2 * Z :=
    (integer_guinand_weil η hη a (show 3 ≤ m by omega)).unique (integer_residue_sum rh hη hT hZ)
  have hleak : |A - vonMangoldt m| ≤ 128 * log m / (m * a^4) := by
    have hl := integerTest_leakage hη ha (m := m) (show 3 ≤ m by omega)
    rw [integerTest_prime_sum hη (show 3 ≤ m by omega)] at hl
    exact hl
  have hdecomp : reconstructedSample m a - vonMangoldt m =
      (1 - W) + (T + (2 * (Z - F) + (A - vonMangoldt m))) := by
    change 1 - 2 * F - vonMangoldt m = _
    rw [hformula]
    ring
  rw [hdecomp]
  calc
    _ ≤ |1 - W| + (|T| + (|2 * (Z - F)| + |A - vonMangoldt m|)) :=
      (abs_add_le _ _).trans (add_le_add le_rfl
        ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))))
    _ ≤ P / m + (24 / m + (2 * (D * log ((m : ℝ) + 10) / m) + 128 * log m / (m * a^4))) := by
      rw [abs_sub_comm 1 W, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (hp m hm)
        (add_le_add ht (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num)) hleak))
    _ ≤ P * log m / m +
        (24 * log m / m + (2 * (D * (3 * log m) / m) + 128 * log m / (m * a^4))) := by
      refine add_le_add (div_le_div_of_nonneg_right (le_mul_of_one_le_right hP hlog) hm₀.le)
        (add_le_add (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hlog) hm₀.le)
          (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl))
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_add_ten_le_three_log hm) hD) hm₀.le
    _ = _ := by field_simp; ring

theorem eventually_reconstructedSample_prime_of_localization (rh : RiemannHypothesis)
    {η : ℝ → ℝ} (hη : SmoothBump η) {a : ℝ} (ha : 0 < a) (ha' : 4 * a < π)
    (hlocal : SamplingCriticalLocalization η a) :
    ∀ᶠ m : ℕ in atTop, 3 * log (m : ℝ) / 4 < reconstructedSample m a ↔ m.Prime := by
  obtain ⟨C,_,herr⟩ := reconstruction_error_of_localization rh hη ha ha' hlocal
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * C)
  filter_upwards [eventually_ge_atTop (6 : ℕ), eventually_ge_atTop N] with m hm hNm
  apply sample_gt_threshold_iff_prime (by omega)
  apply (herr m hm).trans_lt
  have hm₀ : 0 < (m : ℝ) := by positivity
  have hl : 0 < log (m : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le (show 3 ≤ m by omega))
  have hlt := hN.trans_le (Nat.cast_le.mpr hNm)
  rw [div_lt_iff₀ hm₀]
  nlinarith [mul_lt_mul_of_pos_right hlt hl]

theorem eventually_reconstructedSamples_between_squares (rh : RiemannHypothesis)
    {η : ℝ → ℝ} (hη : SmoothBump η) {a : ℝ} (ha : 0 < a) (ha' : 4 * a < π)
    (hlocal : SamplingCriticalLocalization η a) :
    ∀ᶠ n : ℕ in atTop,
      (Finset.Ioo (n^2) ((n+1)^2)).filter
        (fun m : ℕ ↦ 3 * log (m : ℝ) / 4 < reconstructedSample m a) = primesBetweenSquares n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (eventually_reconstructedSample_prime_of_localization rh hη ha ha' hlocal)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [primesBetweenSquares]
  apply Finset.filter_congr
  intro m hm
  have hn₂ : n ≤ n^2 := Nat.le_self_pow (by decide) n
  exact hN m ((hn.trans hn₂).trans (mem_Ioo.mp hm).1.le)

end LegendreConjecture.IntegerSampling

/-- info: 'LegendreConjecture.IntegerSampling.reconstruction_error_of_localization'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.reconstruction_error_of_localization
