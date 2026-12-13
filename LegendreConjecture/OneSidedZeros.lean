module

public import LegendreConjecture.Frontier.SquarePsi
public import LegendreConjecture.OneSidedKernel
public import LegendreConjecture.ZetaZeroWindow
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# A one-sided cutoff reduction for Legendre's conjecture

The explicit formula, uniform mean-square bound, and aggregate low-cutoff
estimate are hypotheses. The cutoff-measure hypothesis applies to every
sufficiently large anchor. The derivation checks the kernel sign, proper-power
error, Cauchy–Schwarz estimate and numerical margin in Lean.
-/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Real Set

/-- The cutoff ratios used in the explicit formula. Omitting the lower endpoint
has no effect on the integrals or Lebesgue measures. -/
def window : Set ℝ := Ioc (1 / 2) (2 * π)

def weight (t : ℝ) : ℝ := (1 - cos t) / (2 * π)

def threshold : ℝ := 157 / 1000

def exceptional (A : ℝ → ℝ) : Set ℝ := window ∩ {t | threshold * t < A t}

def emptyInterval (n : ℕ) : Prop :=
  ¬ ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

theorem emptyInterval.primes_eq_empty {n : ℕ} (he : emptyInterval n) :
    primesBetweenSquares n = ∅ :=
  Finset.eq_empty_of_forall_notMem fun p hp ↦
    he ⟨p,(mem_primesBetweenSquares.mp hp).1,(mem_primesBetweenSquares.mp hp).2⟩

private theorem weight_nonnegative (t : ℝ) : 0 ≤ weight t :=
  div_nonneg (sub_nonneg.mpr (cos_le_one t)) (by positivity)

private theorem weight_le (t : ℝ) : weight t ≤ 1 / π := by
  unfold weight
  apply (div_le_iff₀ (by positivity : 0 < 2 * π)).2
  rw [show 1 / π * (2 * π) = 2 by field_simp]
  linarith [neg_one_le_cos t]

private theorem integral_weight (a b : ℝ) :
    (∫ t in a..b, weight t) = (b - a - (sin b - sin a)) / (2 * π) := by
  unfold weight
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub, integral_cos]
  · simp [intervalIntegral.integral_const, smul_eq_mul]
  · exact continuous_const.intervalIntegrable _ _
  · exact continuous_cos.intervalIntegrable _ _

private theorem integral_weight_moment :
    (∫ t in (0 : ℝ)..2 * π, t * weight t) = π :=
  integral_oneSidedWeight_moment

def lowMass : ℝ := (1 / 2 - sin (1 / 2)) / (2 * π)

def lowCutoffCost : ℝ := 4 * weight (1 / 2) / π ^ 2

theorem numerical_slack : 2 * π * threshold + lowMass + lowCutoffCost < 999 / 1000 := by
  have hp : (314 / 100 : ℝ) < π := by linarith [pi_gt_d20]
  have hp' : π < (31416 / 10000 : ℝ) := by linarith [pi_lt_d20]
  have hm : lowMass ≤ 1 / (96 * π) := by
    unfold lowMass
    have hs := sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [show 1 / (96 * π) = (1 / 48 : ℝ) / (2 * π) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hs]
  have hcost : lowCutoffCost ≤ 1 / (4 * π ^ 3) := by
    have hc : 1 - cos (1 / 2) ≤ (1 / 8 : ℝ) := by
      have h := sq_le_sq.mpr (abs_sin_le_abs (x := (1 / 4 : ℝ)))
      rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, cos_two_mul_eq_one_sub]
      nlinarith
    unfold lowCutoffCost weight
    rw [show 4 * ((1 - cos (1 / 2)) / (2 * π)) / π ^ 2 =
        (1 - cos (1 / 2)) * (2 / π ^ 3) by field_simp; ring]
    have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 / π ^ 3 by positivity)
    convert h using 1; ring
  have hm' : 1 / (96 * π) ≤ 1 / (96 * (314 / 100 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc' : 1 / (4 * π ^ 3) ≤ 1 / (4 * (314 / 100 : ℝ) ^ 3) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp.le _) (by norm_num))
  unfold threshold
  linarith

private theorem weighted_upper {A : ℝ → ℝ} {K : ℝ}
    (hm : Measurable A) (hA : MemLp A 2 (volume.restrict window))
    (hK : (∫ t in window, A t ^ 2) ≤ K) :
    (∫ t in window, weight t * (2 * A t)) ≤
      2 * π * threshold + (2 / π) * sqrt K * sqrt (volume.real (exceptional A)) := by
  let E := exceptional A
  have hE : MeasurableSet E := measurableSet_Ioc.inter
    (measurableSet_lt (measurable_const.mul measurable_id) hm)
  have hEW : E ⊆ window := inter_subset_left
  have hW : MeasurableSet window := measurableSet_Ioc
  have hEfinite : volume E ≠ ⊤ := ne_top_of_le_ne_top (measure_Ioc_lt_top.ne) (measure_mono hEW)
  let : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hEfinite.lt_top⟩
  have hAE : MemLp A 2 (volume.restrict E) := hA.mono_measure (Measure.restrict_mono hEW le_rfl)
  let : IsFiniteMeasure (volume.restrict window) := ⟨by simp [window]⟩
  have hAint : IntegrableOn A window := hA.integrable (by norm_num)
  have hSq : IntegrableOn (fun t ↦ A t ^ 2) window :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hA
  have hweighted : IntegrableOn (fun t ↦ weight t * (2 * A t)) window := by
    apply (hAint.const_mul 2).bdd_mul
      (f := weight) (c := 1 / π) (by unfold weight; fun_prop)
    exact ae_of_all _ fun t ↦ by
      simpa [Real.norm_of_nonneg (weight_nonnegative t)] using weight_le t
  have hmoment : IntegrableOn (fun t ↦ t * weight t) (Ioc 0 (2 * π)) := by
    exact ((continuous_id.mul (by unfold weight; fun_prop : Continuous weight)).intervalIntegrable
      0 (2 * π)).1
  have hcomp : window \ E ⊆ Ioc 0 (2 * π) :=
    fun t ht ↦ ⟨by linarith [ht.1.1], ht.1.2⟩
  have hscaled : IntegrableOn (fun t ↦ (2 * threshold) * (t * weight t)) (Ioc 0 (2 * π)) :=
    hmoment.const_mul _
  have hgood : (∫ t in window \ E, weight t * (2 * A t)) ≤ 2 * π * threshold := by
    calc
      _ ≤ ∫ t in window \ E, (2 * threshold) * (t * weight t) := by
        apply setIntegral_mono_on (hweighted.mono_set sdiff_subset)
          (hscaled.mono_set hcomp) (hW.diff hE)
        intro t ht
        have hAt : A t ≤ threshold * t := le_of_not_gt fun h ↦ ht.2 ⟨ht.1, h⟩
        linear_combination 2 * (mul_le_mul_of_nonneg_left hAt (weight_nonnegative t))
      _ ≤ ∫ t in Ioc 0 (2 * π), (2 * threshold) * (t * weight t) := by
        apply setIntegral_mono_set hscaled
        · change ∀ᵐ t ∂volume.restrict (Ioc 0 (2 * π)), 0 ≤ (2 * threshold) * (t * weight t)
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact ae_of_all _ fun t ht ↦ by
            have ht0 : 0 ≤ t := ht.1.le
            have hw := weight_nonnegative t
            unfold threshold
            positivity
        · exact Filter.Eventually.of_forall hcomp
      _ = _ := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * π),
          integral_weight_moment]
        ring
  have hCS : (∫ t in E, |A t|) ≤ sqrt (∫ t in E, A t ^ 2) * sqrt (volume.real E) := by
    have h := integral_mul_norm_le_Lp_mul_Lq
      (μ := volume.restrict E) (f := A) (g := fun _ ↦ (1 : ℝ))
      (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
      (by simpa using hAE) (by simpa using (memLp_const 1 :
        MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict E)))
    simpa [Real.norm_eq_abs, Real.sqrt_eq_rpow, Real.rpow_natCast, setIntegral_const] using h
  have hbad : (∫ t in E, weight t * (2 * A t)) ≤
      (2 / π) * sqrt K * sqrt (volume.real E) := by
    calc
      _ ≤ ∫ t in E, (2 / π) * |A t| := by
        apply setIntegral_mono_on (hweighted.mono_set hEW)
          ((hAint.mono_set hEW).norm.const_mul _) hE
        intro t _
        calc
          _ ≤ weight t * (2 * |A t|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
              (weight_nonnegative _)
          _ ≤ (2 / π) * |A t| := by
            convert mul_le_mul_of_nonneg_right (weight_le t)
              (show 0 ≤ 2 * |A t| by positivity) using 1; ring
      _ ≤ _ := by
        rw [integral_const_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul_of_nonneg_right
          (sqrt_le_sqrt ?_) (sqrt_nonneg _))) (by positivity)
        exact (setIntegral_mono_set hSq (ae_of_all _ fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall hEW)).trans hK
  have hsplit : E ∪ (window \ E) = window := Set.union_sdiff_cancel hEW
  rw [← hsplit, setIntegral_union disjoint_sdiff_right (hW.diff hE)
    (hweighted.mono_set hEW) (hweighted.mono_set sdiff_subset)]
  linarith

def squareCenter (n : ℕ) : ℝ := (n : ℝ) ^ 2 + n + 1 / 2

def height (n : ℕ) : ℝ := (n : ℝ) + 2

def logOffset (n m : ℕ) : ℝ := height n * (log m - log (squareCenter n))

theorem mem_square_interval_of_logOffset {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hu : |logOffset n m| ≤ 1) : m ∈ Ioo (n ^ 2) ((n + 1) ^ 2) := by
  by_contra h
  apply (not_lt_of_ge hu)
  apply one_lt_abs_logOffset_of_outside hn hm
  simp only [Set.mem_Ioo] at h
  omega

/-- Includes the entire prime-side support when the bump is supported in `(-1, 1)`. -/
def primeTerms (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 ⌈exp (log (squareCenter n) + 1)⌉₊

def primeWeight (η : ℝ → ℝ) (n m : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt m * η (log m - log (squareCenter n)) / sqrt m

/-- The sine kernel with its continuous value at zero. -/
def kernel (u t : ℝ) : ℝ := (t / π) * sinc (t * u)

@[fun_prop] private theorem continuous_kernel (u : ℝ) : Continuous (kernel u) := by
  unfold kernel
  exact (continuous_id.div_const _).mul (continuous_sinc.comp (continuous_id.mul_const _))

def fullKernel (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..2 * π, weight t * kernel u t

theorem kernel_eq_sin_div {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
    kernel u t = sin (t * u) / (π * u) := by
  by_cases ht : t = 0
  · simp [kernel, ht]
  · rw [kernel, sinc_of_ne_zero (mul_ne_zero ht hu)]
    field_simp

theorem fullKernel_nonpos {u : ℝ} (hu : 1 < |u|) : fullKernel u ≤ 0 :=
  integral_oneSidedKernel_nonpos u hu

/-- The only part of the full signed sum that can contribute positively. -/
def interiorKernelSum (η : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ 1),
    primeWeight η n m * fullKernel (logOffset n m)

private theorem fullKernel_le_one (u : ℝ) : fullKernel u ≤ 1 :=
  integral_oneSidedKernel_le_one u

/-- The project's proper prime-power budget normalized by the anchor. -/
def properPowerBound (n : ℕ) : ℝ := squarePrimePowerBudget n / n

theorem eventually_properPowerBound_small : ∀ᶠ n : ℕ in atTop, properPowerBound n ≤ 1 / 4000 := by
  have h := squarePrimePowerBudget_isLittleO.def (show (0 : ℝ) < 1 / 4000 by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hb hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_of_nonneg hp.le] at hb
  exact (div_le_iff₀ hp).2 ((le_abs_self _).trans hb)

/-- The full kernel can gain at most the prime mass and the proper-power budget. -/
theorem interior_sum_le_prime_mass {B : ℝ} {η : ℝ → ℝ} {n : ℕ}
    (hη : ∀ x, 0 ≤ η x) (hη' : ∀ x, η x ≤ 1) (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n) with ¬ m.Prime,
      ArithmeticFunction.vonMangoldt m) ≤ B →
    interiorKernelSum η n ≤ B / n +
      (∑ p ∈ primesBetweenSquares n, log p) / n := by
  intro hB
  let S := (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ 1)
  let I := (Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m ↦ ¬m.Prime)
  have hS (m : ℕ) (hm : m ∈ S) : m ∈ Ioo (n ^ 2) ((n + 1) ^ 2) := by
    obtain ⟨ht, hl⟩ := Finset.mem_filter.mp hm
    exact mem_square_interval_of_logOffset hn (Finset.mem_Icc.mp ht).1 hl
  have hSI : S ⊆ I ∪ primesBetweenSquares n := by
    intro m hm
    by_cases h : m.Prime
    · exact Finset.mem_union_right _ (mem_primesBetweenSquares.mpr ⟨hS m hm, h⟩)
    obtain ⟨ha, hb⟩ := hS m hm
    have htop : m ≤ n ^ 2 + 2 * n := by nlinarith
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ha, htop⟩,h⟩)
  have hd : Disjoint I (primesBetweenSquares n) := by
    exact Finset.disjoint_left.mpr fun _ hm hp ↦
      (Finset.mem_filter.mp hm).2 (mem_primesBetweenSquares.mp hp).2
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcoeff (m : ℕ) (hm : m ∈ S) :
      primeWeight η n m * fullKernel (logOffset n m) ≤
        ArithmeticFunction.vonMangoldt m / n := by
    have hl : (n : ℝ) ≤ sqrt m := le_sqrt_of_sq_le (by exact_mod_cast (hS m hm).1.le)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    have hp : 0 ≤ primeWeight η n m :=
      div_nonneg (mul_nonneg hΛ (hη _)) (sqrt_nonneg _)
    calc
      _ ≤ primeWeight η n m * 1 :=
        mul_le_mul_of_nonneg_left (fullKernel_le_one _) hp
      _ = primeWeight η n m := mul_one _
      _ ≤ ArithmeticFunction.vonMangoldt m / sqrt m := by
        unfold primeWeight
        apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
        simpa using mul_le_mul_of_nonneg_left (hη' (log m - log (squareCenter n))) hΛ
      _ ≤ _ := div_le_div_of_nonneg_left hΛ hn' hl
  change (∑ m ∈ S, _) ≤ _
  calc
    _ ≤ ∑ m ∈ S, ArithmeticFunction.vonMangoldt m / n := Finset.sum_le_sum hcoeff
    _ ≤ ∑ m ∈ I ∪ primesBetweenSquares n, ArithmeticFunction.vonMangoldt m / n :=
      Finset.sum_le_sum_of_subset_of_nonneg hSI (fun _ _ _ ↦ div_nonneg
        ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_union hd, ← Finset.sum_div, ← Finset.sum_div]
      refine add_le_add (div_le_div_of_nonneg_right hB hn'.le) ?_
      exact le_of_eq (congrArg (fun x : ℝ ↦ x / n) (Finset.sum_congr rfl fun _ hp ↦
        ArithmeticFunction.vonMangoldt_apply_prime (mem_primesBetweenSquares.mp hp).2))

/-- On an empty interval, the full transform can only receive positive
contributions from the weighted proper prime powers within the interval. -/
theorem interior_sum_le_properPowerBound {η : ℝ → ℝ} {n : ℕ}
    (hη : ∀ x, 0 ≤ η x) (hη' : ∀ x, η x ≤ 1) (hn : 1 ≤ n)
    (hempty : emptyInterval n) :
    interiorKernelSum η n ≤ properPowerBound n := by
  simpa [hempty.primes_eq_empty, properPowerBound, squarePrimePowerBudget] using
    interior_sum_le_prime_mass hη hη' hn (sum_vonMangoldt_nonprime_between_squares_le n)

private theorem fullKernel_sum_le_interior (η : ℝ → ℝ) (n : ℕ) (hη : ∀ x, 0 ≤ η x) :
    (∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m)) ≤
      interiorKernelSum η n := by
  classical
  rw [interiorKernelSum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro m _
  split_ifs with hm
  · exact le_rfl
  · exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hη _)) (sqrt_nonneg _))
      (fullKernel_nonpos (lt_of_not_ge hm))

def lowKernel (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1 / 2, weight t * kernel u t

/-- Cutoffs below one half contribute no negative kernel mass at low log frequencies. -/
theorem lowKernel_nonneg {u : ℝ} (hu : |u| ≤ 2 * π) : 0 ≤ lowKernel u := by
  have heven : lowKernel (-u) = lowKernel u := by simp [lowKernel, kernel, mul_neg]
  have h : ∀ v : ℝ, 0 ≤ v → v ≤ 2 * π → 0 ≤ lowKernel v := by
    intro v hv hB
    unfold lowKernel
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 / 2 := ht.2
    apply mul_nonneg (weight_nonnegative _)
    by_cases hv0 : v = 0
    · simp [hv0, kernel, div_nonneg ht0 pi_pos.le]
    · rw [kernel_eq_sin_div hv0]
      apply div_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht0 hv) _) (by positivity)
      calc
        t * v ≤ (1 / 2) * (2 * π) :=
          (mul_le_mul_of_nonneg_right ht1 hv).trans
            (mul_le_mul_of_nonneg_left hB (by norm_num))
        _ = π := by ring
  rcases le_total 0 u with hnonneg | hnonpos
  · exact h u hnonneg (by rwa [abs_of_nonneg hnonneg] at hu)
  · rw [← heven]
    exact h (-u) (neg_nonneg.mpr hnonpos) (by rwa [abs_of_nonpos hnonpos] at hu)

/-- Integration by parts controls the negative low-cutoff kernel by an
integrable inverse-square tail. -/
theorem lowKernel_lower {u : ℝ} (hu : u ≠ 0) :
    -(weight (1 / 2) * (1 + cos ((1 / 2) * u))) / (π * u ^ 2) ≤ lowKernel u := by
  let d : ℝ := 1 / 2
  let w' : ℝ → ℝ := fun t ↦ sin t / (2 * π)
  have hw' : Continuous w' := continuous_sin.div_const _
  have hc : Continuous (fun t : ℝ ↦ cos (t * u)) :=
    continuous_cos.comp (continuous_id.mul_const _)
  have hs : Continuous (fun t : ℝ ↦ sin (t * u)) :=
    continuous_sin.comp (continuous_id.mul_const _)
  have hw : Continuous weight := by unfold weight; fun_prop
  have h0 : weight 0 = 0 := by simp [weight]
  have hwInt : (∫ t in (0 : ℝ)..d, w' t) = weight d := by
    simp [w', weight, div_eq_mul_inv, intervalIntegral.integral_mul_const]
  have hcos : -(weight d) ≤ ∫ t in (0 : ℝ)..d, w' t * cos (t * u) := by
    rw [← hwInt, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on (by norm_num [d])
      (hw'.neg.intervalIntegrable _ _) ((hw'.mul hc).intervalIntegrable _ _)
    intro t ht
    have hwt : 0 ≤ w' t := div_nonneg
      (sin_nonneg_of_nonneg_of_le_pi ht.1 (by dsimp [d] at ht; linarith [ht.2, pi_gt_three]))
      (by positivity)
    simpa using mul_le_mul_of_nonneg_left (neg_one_le_cos (t * u)) hwt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := d) (u := weight) (u' := w')
    (v := fun t ↦ -cos (t * u)) (v' := fun t ↦ sin (t * u) * u)
    hw.continuousOn hc.neg.continuousOn
    (fun t _ ↦ by
      unfold weight w'
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_cos t)).div_const (2 * π))
    (fun t _ ↦ by
      have h := ((hasDerivAt_cos (t * u)).comp t ((hasDerivAt_id t).mul_const u)).neg
      change HasDerivAt (fun x : ℝ ↦ -cos (x * u)) (-(-sin (t * u) * (1 * u))) t at h
      simpa only [one_mul, neg_mul, neg_neg] using h)
    (hw'.intervalIntegrable _ _) ((hs.mul_const _).intervalIntegrable _ _)
  simp only [h0, zero_mul, add_zero, mul_neg, intervalIntegral.integral_neg, sub_neg_eq_add,
    ← mul_assoc, intervalIntegral.integral_mul_const] at hparts
  have hre : lowKernel u * (π * u ^ 2) =
      -(weight d * cos (d * u)) + ∫ t in (0 : ℝ)..d, w' t * cos (t * u) := by
    simp only [lowKernel, kernel_eq_sin_div hu, div_eq_mul_inv, ← mul_assoc,
      intervalIntegral.integral_mul_const]
    rw [← hparts]
    field_simp
    congr 1
    funext t
    rw [mul_comm u t]
  have hden : 0 < π * u ^ 2 := mul_pos pi_pos (sq_pos_of_ne_zero hu)
  apply (div_le_iff₀ hden).2
  rw [hre]
  dsimp only [d] at *
  linarith only [hcos, show weight (1 / 2) * (1 + cos ((1 / 2) * u)) =
    weight (1 / 2) + weight (1 / 2) * cos ((1 / 2) * u) by ring]

/-- The nonnegative envelope used to estimate the total low-cutoff correction. -/
def lowKernelEnvelope (u : ℝ) : ℝ :=
  if 2 * π < |u| then weight (1 / 2) * (1 + cos ((1 / 2) * u)) / (π * u ^ 2) else 0

theorem lowKernel_negativePart_le_envelope (u : ℝ) :
    max 0 (-lowKernel u) ≤ lowKernelEnvelope u := by
  unfold lowKernelEnvelope
  split_ifs with hu
  · have hu0 : u ≠ 0 := by
      rintro rfl
      exact (not_lt_of_ge (show 0 ≤ 2 * π by positivity)) (by simpa using hu)
    apply max_le (div_nonneg (mul_nonneg (weight_nonnegative _) (by
      linarith [neg_one_le_cos ((1 / 2) * u)])) (by positivity))
    simpa only [neg_div, neg_neg] using neg_le_neg (lowKernel_lower hu0)
  · simp [lowKernel_nonneg (le_of_not_gt hu)]

def primeSignal (η : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ primeTerms n, primeWeight η n m * kernel (logOffset n m) t

private theorem continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

private theorem continuous_primeSignal (η : ℝ → ℝ) (n : ℕ) : Continuous (primeSignal η n) :=
  continuous_finsetSum _ fun m _ ↦ (continuous_kernel (logOffset n m)).const_mul _

private theorem window_integrable {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f window :=
  (hf.intervalIntegrable _ _).1

private theorem window_weight : (∫ t in window, weight t) = 1 - lowMass := by
  have he : (1 / 2 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
  have hfull : (∫ t in (0 : ℝ)..2 * π, weight t) = 1 := by
    rw [integral_weight]
    simp [Real.sin_two_pi, Real.pi_ne_zero]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (continuous_weight.intervalIntegrable (μ := volume) 0 (1 / 2))
    (continuous_weight.intervalIntegrable (1 / 2) (2 * π))
  rw [hfull, integral_weight 0 (1 / 2), sub_zero, sin_zero, sub_zero,
    intervalIntegral.integral_of_le he] at h
  unfold window lowMass
  linarith

private theorem window_kernel (u : ℝ) :
    (∫ t in window, weight t * kernel u t) = fullKernel u - lowKernel u := by
  have hc := continuous_weight.mul (continuous_kernel u)
  have he : (1 / 2 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
  change (∫ t in Ioc (1 / 2) (2 * π), weight t * kernel u t) = _
  rw [← intervalIntegral.integral_of_le (μ := volume) (f := fun t ↦ weight t * kernel u t) he]
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) (2 * π)))

private theorem window_primeSignal (η : ℝ → ℝ) (n : ℕ) :
    (∫ t in window, weight t * primeSignal η n t) =
      ∑ m ∈ primeTerms n, primeWeight η n m * (fullKernel (logOffset n m) -
        lowKernel (logOffset n m)) := by
  simp only [primeSignal, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    simp_rw [mul_left_comm (weight _) (primeWeight η n m), integral_const_mul, window_kernel]
  · intro m _
    exact window_integrable (continuous_weight.mul ((continuous_kernel _).const_mul _))

private theorem weighted_lower {A : ℝ → ℝ} {η : ℝ → ℝ} {n : ℕ}
    (hA : MemLp A 2 (volume.restrict window))
    (hη : ∀ x, 0 ≤ η x)
    (hformula : ∀ t ∈ window, 1 - primeSignal η n t - 1 / 4000 ≤ 2 * A t)
    (hfull : (∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m)) ≤ 1 / 4000)
    (hlow : (∑ m ∈ primeTerms n, primeWeight η n m * max 0 (-lowKernel (logOffset n m))) ≤
      lowCutoffCost + 1 / 4000) :
    1 - lowMass - lowCutoffCost - 3 / 4000 ≤ ∫ t in window, weight t * (2 * A t) := by
  let : IsFiniteMeasure (volume.restrict window) := ⟨by simp [window]⟩
  have hAint : IntegrableOn A window := hA.integrable (by norm_num)
  have hweighted : IntegrableOn (fun t ↦ weight t * (2 * A t)) window := by
    apply (hAint.const_mul 2).bdd_mul
      (f := weight) (c := 1 / π) continuous_weight.aestronglyMeasurable
    exact ae_of_all _ fun t ↦ by
      simpa [Real.norm_of_nonneg (weight_nonnegative t)] using weight_le t
  have hP : IntegrableOn (fun t ↦ weight t * primeSignal η n t) window :=
    window_integrable (continuous_weight.mul (continuous_primeSignal η n))
  have hM : IntegrableOn weight window := window_integrable continuous_weight
  have hL : (∫ t in window, weight t * (1 - primeSignal η n t - 1 / 4000)) ≤
      ∫ t in window, weight t * (2 * A t) := by
    apply setIntegral_mono_on (window_integrable (continuous_weight.mul
      ((continuous_const.sub (continuous_primeSignal η n)).sub continuous_const)))
      hweighted measurableSet_Ioc
    exact fun t ht ↦ mul_le_mul_of_nonneg_left (hformula t ht) (weight_nonnegative t)
  have hs : (∑ m ∈ primeTerms n, primeWeight η n m *
      (fullKernel (logOffset n m) - lowKernel (logOffset n m))) ≤
      1 / 4000 + (lowCutoffCost + 1 / 4000) := by
    simp_rw [sub_eq_add_neg, mul_add, Finset.sum_add_distrib]
    apply add_le_add hfull
    apply le_trans (Finset.sum_le_sum fun m _ ↦ ?_) hlow
    exact mul_le_mul_of_nonneg_left (le_max_right _ _)
      (div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hη _)) (sqrt_nonneg _))
  have hm : (∫ t in window, weight t) ≤ 1 := by
    rw [window_weight]
    have hs := sin_lt (show (0 : ℝ) < 1 / 2 by norm_num)
    have hl : 0 ≤ lowMass := div_nonneg (sub_nonneg.mpr hs.le) (by positivity)
    linarith
  simp_rw [mul_sub, mul_one] at hL
  have hE : IntegrableOn (fun t ↦ weight t * (1 / 4000 : ℝ)) window :=
    window_integrable (continuous_weight.mul_const _)
  have hMP : IntegrableOn (fun t ↦ weight t - weight t * primeSignal η n t) window := hM.sub hP
  rw [integral_sub hMP hE, integral_sub hM hP, integral_mul_const, window_primeSignal] at hL
  rw [window_weight] at hm hL
  linarith

/-- An explicit threshold for the Lebesgue measure of exceptional cutoffs. -/
def measureBound (K : ℝ) : ℝ := (1 / (4000 * (1 + (2 / π) * sqrt K))) ^ 2

theorem measureBound_pos (K : ℝ) : 0 < measureBound K := by
  unfold measureBound
  positivity

/-- The explicit formula and prime-side bounds force a positive measure of cutoffs
with excessive one-sided bias whenever the signed full-kernel sum is small. -/
theorem exceptional_measure_gt {A : ℝ → ℝ} {η : ℝ → ℝ} {n : ℕ} {K : ℝ}
    (hm : Measurable A) (hA : MemLp A 2 (volume.restrict window))
    (hK : (∫ t in window, A t ^ 2) ≤ K)
    (hη : ∀ x, 0 ≤ η x)
    (hformula : ∀ t ∈ window, 1 - primeSignal η n t - 1 / 4000 ≤ 2 * A t)
    (hfull : (∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m)) ≤ 1 / 4000)
    (hlow : (∑ m ∈ primeTerms n, primeWeight η n m * max 0 (-lowKernel (logOffset n m))) ≤
      lowCutoffCost + 1 / 4000) :
    measureBound K < volume.real (exceptional A) := by
  have hUpper := weighted_upper hm hA hK
  have hLower := weighted_lower hA hη hformula hfull hlow
  by_contra! hsmall
  let M := (2 / π) * sqrt K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpos : 0 < (4000 : ℝ) * (1 + M) := by positivity
  have hs := sqrt_le_sqrt hsmall
  change sqrt (volume.real (exceptional A)) ≤ sqrt ((1 / (4000 * (1 + M))) ^ 2) at hs
  rw [sqrt_sq (by positivity)] at hs
  have hprod : M * sqrt (volume.real (exceptional A)) ≤ 1 / 4000 := by
    calc
      _ ≤ M * (1 / (4000 * (1 + M))) := mul_le_mul_of_nonneg_left hs hM
      _ ≤ 1 / 4000 := by
        rw [mul_one_div]
        apply (div_le_iff₀ hpos).2
        ring_nf
        linarith
  dsimp only [M] at hprod
  linarith [numerical_slack]

/-- The full set of positive-imaginary zeros at the largest cutoff. -/
def zerosThroughWindow (n : ℕ) (right : ℝ := 2 * π) : Finset ℂ :=
  (finite_positive_zeta_zeros (right * height n)).toFinset

/-- The cosine sum divided by the anchor height. The analytic order counts
multiplicity, and each indicator includes a zero exactly at its cutoff. -/
def zeroSignalThrough (n : ℕ) (right t : ℝ) : ℝ :=
  ∑ z ∈ zerosThroughWindow n right, {r : ℝ | z.im ≤ r * height n}.indicator
    (fun _ ↦ (analyticOrderNatAt riemannZeta z : ℝ) *
      cos (z.im * log (squareCenter n)) / height n) t

def zeroSignal (n : ℕ) : ℝ → ℝ := zeroSignalThrough n (2 * π)

private theorem measurable_cutoff (n : ℕ) (z : ℂ) :
    MeasurableSet {r : ℝ | z.im ≤ r * height n} :=
  measurableSet_le measurable_const (measurable_id.mul_const _)

theorem measurable_zeroSignalThrough (n : ℕ) (right : ℝ) :
    Measurable (zeroSignalThrough n right) := by
  unfold zeroSignalThrough
  fun_prop (disch := exact measurable_cutoff _ _)

private theorem memLp_zeroSignal (n : ℕ) :
    MemLp (zeroSignal n) 2 (volume.restrict window) := by
  let : IsFiniteMeasure (volume.restrict window) := ⟨by simp [window]⟩
  unfold zeroSignal zeroSignalThrough
  apply memLp_finsetSum
  -- Mathlib 4.34 takes measurable sets here, while 4.36 takes null-measurable sets.
  exact fun z _ ↦ (memLp_const _).indicator (by
    solve_by_elim only [measurable_cutoff n z,
      (measurable_cutoff n z).nullMeasurableSet (μ := volume.restrict window)])

/-- The explicit formula, mean square, and total low-cutoff correction estimates
at an individual anchor. -/
structure AnchorEstimates (η : ℝ → ℝ) (K : ℝ) (n : ℕ) : Prop where
  meanSquare : (∫ t in window, zeroSignal n t ^ 2) ≤ K
  explicitFormula : ∀ t ∈ window, 1 - primeSignal η n t - 1 / 4000 ≤ 2 * zeroSignal n t
  lowCutoff : (∑ m ∈ primeTerms n, primeWeight η n m * max 0 (-lowKernel (logOffset n m))) ≤
    lowCutoffCost + 1 / 4000

theorem empty_forces_exceptional_cutoffs {η : ℝ → ℝ} {K : ℝ} {n : ℕ}
    (hη : ∀ x, 0 ≤ η x) (hη' : ∀ x, η x ≤ 1) (hn : 1 ≤ n)
    (h : AnchorEstimates η K n) (hpower : properPowerBound n ≤ 1 / 4000)
    (hempty : emptyInterval n) :
    measureBound K < volume.real (exceptional (zeroSignal n)) :=
  exceptional_measure_gt (A := zeroSignal n) (measurable_zeroSignalThrough n (2 * π))
    (memLp_zeroSignal n)
    h.meanSquare hη h.explicitFormula
    ((fullKernel_sum_le_interior η n hη).trans
      ((interior_sum_le_properPowerBound hη hη' hn hempty).trans hpower)) h.lowCutoff

/-- A bound tending to zero for the exceptional cutoff measure at each anchor
gives a prime in every sufficiently large square interval. -/
theorem eventuallyLegendre_of_cutoffs {η : ℝ → ℝ} {K : ℝ}
    (hη : ∀ x, 0 ≤ η x) (hη' : ∀ x, η x ≤ 1)
    (hanalytic : ∀ᶠ n in atTop, AnchorEstimates η K n)
    (hcutoffs : Tendsto (fun n ↦ volume.real (exceptional (zeroSignal n))) atTop (nhds 0)) :
    EventuallyLegendre := by
  have hsmall := (tendsto_order.mp hcutoffs).2 _ (measureBound_pos K)
  filter_upwards [hanalytic, hsmall, eventually_ge_atTop (1 : ℕ),
    eventually_properPowerBound_small] with n ha he hn hp
  by_contra hempty
  exact (empty_forces_exceptional_cutoffs hη hη' hn ha hp hempty).not_gt he

/-- An effective estimate at each anchor beyond the certified prefix gives
the project definition of Legendre's conjecture. -/
theorem legendre_of_cutoff_estimate {η : ℝ → ℝ} {K : ℝ} {N : ℕ}
    (hη : ∀ x, 0 ≤ η x) (hη' : ∀ x, η x ≤ 1) (hprefix : LegendreThrough N)
    (hanalytic : ∀ n, N < n → AnchorEstimates η K n)
    (hpower : ∀ n, N < n → properPowerBound n ≤ 1 / 4000)
    (hcutoffs : ∀ n, N < n → volume.real (exceptional (zeroSignal n)) ≤ measureBound K) :
    LegendreConjecture := by
  apply legendre_of_prefix_and_tail hprefix
  intro n hn
  by_contra hempty
  exact (empty_forces_exceptional_cutoffs hη hη' (by omega) (hanalytic n hn)
    (hpower n hn) hempty).not_ge (hcutoffs n hn)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.numerical_slack' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.numerical_slack

/-- info: 'LegendreConjecture.OneSidedZeros.empty_forces_exceptional_cutoffs' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.empty_forces_exceptional_cutoffs

/-- info: 'LegendreConjecture.OneSidedZeros.eventuallyLegendre_of_cutoffs' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventuallyLegendre_of_cutoffs

/-- info: 'LegendreConjecture.OneSidedZeros.legendre_of_cutoff_estimate' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.legendre_of_cutoff_estimate
