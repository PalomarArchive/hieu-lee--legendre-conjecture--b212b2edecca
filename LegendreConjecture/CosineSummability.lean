module

public import LegendreConjecture.ZeroBands
public import LegendreConjecture.LogTransform
public import LegendreConjecture.CosineExplicit
public import LegendreConjecture.CosineResidues
import LegendreConjecture.TrivialMultiplicity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute summability estimates for the compact log-axis cosine tests. -/

public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

open Filter Finset MeasureTheory OneSidedZeros PrimePowerFilter Real Set
open scoped ComplexConjugate ContDiff Interval Topology

private theorem smooth_sinc : ContDiff ℝ ∞ sinc := by
  rw [sinc_eq_dslope]
  exact contDiff_iff_contDiffAt.mpr fun x ↦ ((analyticAt_sin (x := x)).dslope 0).contDiffAt

private def expWeight (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((z - 1 / 2) * y)

private theorem hasDerivAt_expWeight (z : ℂ) (y : ℝ) :
    HasDerivAt (expWeight z) ((z - 1 / 2) * expWeight z y) y := by
  have hl : HasDerivAt (fun t : ℝ ↦ (z - 1 / 2) * (t : ℂ)) (z - 1 / 2) y := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (z - 1 / 2)
  simpa only [expWeight, mul_comm (Complex.exp _)] using! hl.cexp

private theorem norm_expWeight_le {z : ℂ} (hz : z.re ≤ 1) {y B : ℝ}
    (hy : 0 ≤ y) (hB : y ≤ B) : ‖expWeight z y‖ ≤ exp (B / 2) := by
  rw [expWeight, Complex.norm_exp]
  apply exp_le_exp.mpr
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, mul_zero,
    sub_zero]
  exact (mul_le_mul_of_nonneg_right (by linarith : z.re - 1 / 2 ≤ 1 / 2) hy).trans
    (by linarith)

private theorem integration_step {f : ℝ → ℝ} {l r : ℝ} (h : ContDiffOn ℝ 1 f [[l, r]])
    (h' : ContinuousOn (derivWithin f [[l, r]]) [[l, r]]) (z : ℂ) :
    (z - 1 / 2) * (∫ y in l..r, expWeight z y * (f y : ℂ)) =
      expWeight z r * (f r : ℂ) - expWeight z l * (f l : ℂ) -
        ∫ y in l..r, expWeight z y * ((derivWithin f [[l, r]] y : ℝ) : ℂ) := by
  have hu : Continuous (expWeight z) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_expWeight z y).continuousAt
  have hd : ContinuousOn (fun y ↦ ((derivWithin f [[l, r]] y : ℝ) : ℂ)) [[l, r]] :=
    Complex.continuous_ofReal.comp_continuousOn h'
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun y _ ↦ (hasDerivAt_expWeight z y).hasDerivWithinAt)
      (fun y hy ↦ (h.differentiableOn (by simp) y hy).hasDerivWithinAt.ofReal_comp)
      (a := l) (b := r) ((continuous_const.mul hu).intervalIntegrable _ _)
      (hd.intervalIntegrable)
  have he : (∫ y in l..r, ((z - 1 / 2) * expWeight z y) * (f y : ℂ)) =
      (z - 1 / 2) * (∫ y in l..r, expWeight z y * (f y : ℂ)) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [he] at e
  linear_combination e

private theorem interval_derivative_bound {f : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (hf : ContDiffOn ℝ 2 f [[l, r]]) {B : ℝ} (hl : 0 ≤ l) (hr : r ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ≤ 1 →
      ‖(z - 1 / 2) * (∫ y in l..r, expWeight z y * ((derivWithin f [[l, r]] y : ℝ) : ℂ))‖ ≤ C := by
  let d := derivWithin f [[l, r]]
  let dd := derivWithin d [[l, r]]
  have hDiff := uniqueDiffOn_uIcc hlr.ne
  have hd : ContDiffOn ℝ 1 d [[l, r]] := hf.derivWithin hDiff (by norm_num)
  have hdd : ContinuousOn dd [[l, r]] := hd.continuousOn_derivWithin hDiff (by simp)
  obtain ⟨M, hM⟩ := isCompact_uIcc.bddAbove_image hdd.norm
  have hbound (z : ℂ) (hz : z.re ≤ 1) (y : ℝ) (hy : y ∈ [[l, r]]) :
      ‖expWeight z y * (dd y : ℂ)‖ ≤ exp (B / 2) * max M 0 := by
    have hy' : y ∈ Icc l r := by simpa only [uIcc_of_le hlr.le] using hy
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (norm_expWeight_le hz (hl.trans hy'.1) (hy'.2.trans hr))
      ((hM (mem_image_of_mem _ hy)).trans (le_max_left _ _)) (norm_nonneg _) (exp_pos _).le
  refine ⟨exp (B / 2) * (‖d r‖ + ‖d l‖ + max M 0 * |r - l|), by positivity, ?_⟩
  intro z hz
  rw [integration_step hd hdd z]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y hy ↦ hbound z hz y (uIoc_subset_uIcc hy))
  calc
    _ ≤ ‖expWeight z r * (d r : ℂ)‖ + ‖expWeight z l * (d l : ℂ)‖ +
        ‖∫ y in l..r, expWeight z y * (dd y : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ exp (B / 2) * ‖d r‖ + exp (B / 2) * ‖d l‖ +
        exp (B / 2) * max M 0 * |r - l| := by
      simp only [norm_mul, Complex.norm_real]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (norm_expWeight_le hz (hl.trans hlr.le) hr) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_expWeight_le hz hl (hlr.le.trans hr)) (norm_nonneg _)))
        hI
    _ = _ := by ring

/-- Two integrations by parts on a finite partition yield quadratic transform decay.
The first boundary terms cancel by continuity, while the derivative jumps only
contribute to the constant. -/
theorem logTransform_piecewise_decay {F : ℝ → ℝ} (hF : Continuous F) {a : ℕ → ℝ}
    (ha : StrictMono a) (k : ℕ) (h₀ : 0 ≤ a 0)
    (hs : Function.support F ⊆ Ioo (a 0) (a k))
    (hp : ∀ j < k, ContDiffOn ℝ 2 F [[a j, a (j + 1)]]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ≤ 1 →
      ‖logTransform F z‖ ≤ C / (1 + ‖z - 1 / 2‖)^2 := by
  let I (j : ℕ) := [[a j, a (j + 1)]]
  let d (j : ℕ) := derivWithin F (I j)
  let J (z : ℂ) (j : ℕ) := ∫ y in a j..a (j + 1), expWeight z y * (d j y : ℂ)
  have hconst (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      (j < k → ∀ z : ℂ, z.re ≤ 1 → ‖(z - 1 / 2) * J z j‖ ≤ C) := by
    by_cases hj : j < k
    · obtain ⟨C, hc, hC⟩ := interval_derivative_bound (ha (Nat.lt_succ_self j)) (hp j hj)
        (h₀.trans (ha.monotone (Nat.zero_le j))) (ha.monotone (Nat.succ_le_of_lt hj))
      exact ⟨C, hc, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun h ↦ (hj h).elim⟩
  choose C hc hC using hconst
  let D := ∑ j ∈ range k, C j
  have hD : 0 ≤ D := sum_nonneg fun j _ ↦ hc j
  have hends (y : ℝ) (hy : y ∉ Ioo (a 0) (a k)) : F y = 0 :=
    Function.notMem_support.mp fun hy' ↦ hy (hs hy')
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a 0) (b := a k)).bddAbove_image hF.norm.continuousOn
  let M₀ := exp (a k / 2) * max M 0 * |a k - a 0|
  refine ⟨2 * (M₀ + D), by dsimp [M₀]; positivity, fun z hz ↦ ?_⟩
  let g (y : ℝ) := expWeight z y * (F y : ℂ)
  let A : ℂ := z - 1 / 2
  have hg : Continuous g := by unfold g expWeight; fun_prop
  have hg_int : logTransform F z = ∫ y in a 0..a k, g y := by
    rw [intervalIntegral.integral_of_le (ha.monotone (Nat.zero_le k)),
      ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro y hy
      simp [g, hends y (fun hy' ↦ hy (Ioo_subset_Icc_self hy'))]
  have hW : ‖logTransform F z‖ ≤ M₀ := by
    rw [hg_int]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy ↦ ?_)
    have hy' : y ∈ Icc (a 0) (a k) :=
      (uIcc_of_le (ha.monotone (Nat.zero_le k))) ▸ uIoc_subset_uIcc hy
    dsimp only [g]
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (norm_expWeight_le hz (h₀.trans hy'.1) hy'.2)
      ((hM (mem_image_of_mem _ hy')).trans (le_max_left _ _)) (norm_nonneg _) (exp_pos _).le
  have hfirst (j : ℕ) (hj : j ∈ range k) :
      A * (∫ y in a j..a (j + 1), g y) = g (a (j + 1)) - g (a j) - J z j := by
    have h := hp j (mem_range.mp hj)
    have hd := h.continuousOn_derivWithin (uniqueDiffOn_uIcc (ha (Nat.lt_succ_self j)).ne) (by simp)
    exact integration_step (h.of_le (by simp)) hd z
  have htel (m : ℕ) : (∑ j ∈ range m, (g (a (j + 1)) - g (a j))) = g (a m) - g (a 0) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  have hfirst' : A * logTransform F z = -(∑ j ∈ range k, J z j) := by
    rw [hg_int,
      ← intervalIntegral.sum_integral_adjacent_intervals (fun _ _ ↦ hg.intervalIntegrable _ _),
      mul_sum]
    rw [sum_congr rfl hfirst, sum_sub_distrib, htel, show g (a k) = 0 by simp [g, hends],
      show g (a 0) = 0 by simp [g, hends], sub_self, zero_sub]
  have hsecond : ‖A‖^2 * ‖logTransform F z‖ ≤ D := by
    rw [← norm_pow, ← norm_mul, pow_two, mul_assoc, hfirst', mul_neg, norm_neg, mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ hC j (mem_range.mp hj) z hz)
  apply (le_div_iff₀ (by positivity)).2
  change ‖logTransform F z‖ * (1 + ‖A‖)^2 ≤ 2 * (M₀ + D)
  nlinarith only [hW, hsecond, mul_nonneg (sq_nonneg (‖A‖ - 1)) (norm_nonneg (logTransform F z))]

private theorem zeta_order_conj {z : ℂ} (hz : riemannZeta z = 0) (hi : 0 < z.im) :
    zeroMass (conj z) = zeroMass z := by
  have hne : z ≠ 1 := by rintro rfl; simp at hi
  have hne' : conj z ≠ (1 : ℂ) := by
    intro h
    apply hne
    simpa using congrArg (conj : ℂ → ℂ) h
  have ha := analyticOn_riemannZeta z (by simpa using hne)
  have ha' := analyticOn_riemannZeta (conj z) (by simpa using hne')
  have hm := analyticOrderNatAt_riemannZeta_pos hz hi
  have hfin : analyticOrderAt riemannZeta z ≠ ⊤ := by
    intro h
    simp [analyticOrderNatAt, h] at hm
  obtain ⟨g, hg, hg0, hfg⟩ := ha.analyticOrderAt_ne_top.mp hfin
  let g' : ℂ → ℂ := conj ∘ g ∘ conj
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
    simpa using Complex.continuous_conj.tendsto (conj z)
  have hnearg : ∀ᶠ w in 𝓝 (conj z), w ∈ {w : ℂ | AnalyticAt ℂ g (conj w)} :=
    ht.eventually hg.eventually_analyticAt
  have hg' : AnalyticAt ℂ g' (conj z) :=
    DifferentiableOn.analyticAt
      (fun w hw ↦ (differentiableAt_conj_conj_iff.mpr
        (show AnalyticAt ℂ g (conj w) from hw).differentiableAt).differentiableWithinAt)
      hnearg
  have hfact : analyticOrderAt riemannZeta (conj z) = analyticOrderNatAt riemannZeta z := by
    refine ha'.analyticOrderAt_eq_natCast.mpr ⟨g', hg', by simpa [g'], ?_⟩
    filter_upwards [ht.eventually hfg] with w hw
    have hw' := congrArg (conj : ℂ → ℂ) hw
    change conj (riemannZeta (conj w)) =
      conj ((conj w - z) ^ analyticOrderNatAt riemannZeta z * g (conj w)) at hw'
    simpa only [g', Function.comp_apply, smul_eq_mul, map_mul, map_pow, map_sub,
      Complex.conj_conj, ← riemannZeta_conj] using hw'
  unfold zeroMass
  simpa [analyticOrderNatAt] using congrArg (fun e : ℕ∞ ↦ (e.toNat : ℝ)) hfact

open scoped Classical in
private def spectralWeight (z : ℂ) : ℝ :=
  if riemannZeta z = 0 then zeroMass z / (1 + ‖z - 1 / 2‖)^2 else 0

private theorem spectralWeight_nonneg (z : ℂ) : 0 ≤ spectralWeight z := by
  unfold spectralWeight
  split
  · exact div_nonneg (zeroMass_nonneg _) (by positivity)
  · exact le_rfl

private theorem summable_positive_spectralWeight :
    Summable (({z : ℂ | 0 < z.im}).indicator spectralWeight) := by
  classical
  obtain ⟨K, hK, hcount⟩ := zeta_unit_count
  let majorant (j : ℕ) : ℝ := (2 * K * (10 : ℝ) ^ (1/2 : ℝ)) *
    ((j : ℝ) + 1) ^ (-(3/2) : ℝ)
  have hmajor : Summable majorant := by
    have hp := Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)
    simpa only [majorant, Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).2 hp).mul_left (2 * K * (10 : ℝ) ^ (1 / 2 : ℝ))
  refine summable_of_sum_le (c := ∑' j, majorant j) (fun z ↦
    indicator_nonneg (fun _ _ ↦ spectralWeight_nonneg _ ) _) fun T ↦ ?_
  let S := T.filter (fun z ↦ riemannZeta z = 0 ∧ 0 < z.im)
  let j (z : ℂ) := ⌊z.im⌋₊
  have hS {z : ℂ} (hz : z ∈ S) : riemannZeta z = 0 ∧ 0 < z.im := (mem_filter.mp hz).2
  have hex : (∑ z ∈ T, ({z : ℂ | 0 < z.im}).indicator spectralWeight z) =
      ∑ z ∈ S, spectralWeight z := by
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : riemannZeta z = 0 <;> by_cases hi : 0 < z.im <;> simp [spectralWeight, hz, hi]
  have hbin (i : ℕ) :
      (∑ z ∈ S.filter (fun z ↦ j z = i), spectralWeight z) ≤ majorant i := by
    let U := S.filter (fun z ↦ j z = i)
    have hU {z : ℂ} (hz : z ∈ U) := hS (mem_filter.mp hz).1
    have hi {z : ℂ} (hz : z ∈ U) : (i : ℝ) ≤ z.im ∧ z.im < (i : ℝ) + 1 := by
      have heq := (mem_filter.mp hz).2
      exact (Nat.floor_eq_iff (hU hz).2.le).mp heq
    have htotal : (∑ z ∈ U, zeroMass z) ≤ K * log ((i : ℝ) + 10) := by
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)]
      refine hcount (i : ℝ) U fun z hz ↦ ⟨(hU hz).1, (hU hz).2, abs_le.mpr ?_⟩
      exact ⟨by linarith [(hi hz).1], by linarith [(hi hz).2]⟩
    have hlog : log ((i : ℝ) + 10) ≤ 2 * (10 : ℝ) ^ (1/2 : ℝ) * ((i : ℝ) + 1) ^ (1/2 : ℝ) := by
      calc
        _ ≤ ((i : ℝ) + 10) ^ (1/2 : ℝ) / (1/2) :=
          Real.log_le_rpow_div (by positivity) (by norm_num)
        _ ≤ (10 * ((i : ℝ) + 1)) ^ (1/2 : ℝ) / (1/2) := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
            (by norm_num)
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    calc
      _ ≤ ∑ z ∈ U, zeroMass z / ((i : ℝ) + 1)^2 := by
        apply sum_le_sum
        intro z hz
        rw [spectralWeight, ite_eq_left (hU hz).1]
        have hb : z.im ≤ ‖z - 1 / 2‖ := by
          have ht := Complex.abs_im_le_norm (z - 1 / 2)
          have he : (z - 1 / 2).im = z.im := by norm_num
          rw [he] at ht
          exact (le_abs_self _).trans ht
        exact div_le_div_of_nonneg_left (zeroMass_nonneg _)
          (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [(hi hz).1]) _)
      _ = (∑ z ∈ U, zeroMass z) / ((i : ℝ) + 1)^2 := by rw [sum_div]
      _ ≤ K * log ((i : ℝ) + 10) / ((i : ℝ) + 1)^2 :=
        div_le_div_of_nonneg_right htotal (by positivity)
      _ ≤ K * (2 * (10 : ℝ) ^ (1/2 : ℝ) * ((i : ℝ) + 1) ^ (1/2 : ℝ)) / ((i : ℝ) + 1)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by linarith)) (by positivity)
      _ = majorant i := by
        dsimp only [majorant]
        rw [show (-(3 / 2) : ℝ) = 1/2 - (2 : ℕ) by norm_num,
          Real.rpow_sub_natCast (by positivity)]
        ring
  rw [hex, ← sum_fiberwise_of_maps_to (t := S.image j) (fun z hz ↦ mem_image_of_mem j hz)]
  exact (sum_le_sum fun i _ ↦ hbin i).trans (hmajor.sum_le_tsum _ fun i _ ↦ by
    dsimp [majorant]; positivity)

private theorem summable_spectralWeight : Summable spectralWeight := by
  classical
  let p := ({z : ℂ | 0 < z.im}).indicator spectralWeight
  let m := ({z : ℂ | z.im < 0}).indicator spectralWeight
  let r := ({z : ℂ | z.im = 0 ∧ 0 < z.re}).indicator spectralWeight
  let t := ({z : ℂ | z.re ≤ 0}).indicator spectralWeight
  have hp : Summable p := summable_positive_spectralWeight
  have hm : Summable m := by
    have he (z : ℂ) : p (conj z) = m z := by
      have hsign : (0 : ℝ) < (conj z).im ↔ z.im < 0 := by simp
      by_cases hi : z.im < 0
      · have hi' := hsign.mpr hi
        have hz : riemannZeta (conj z) = 0 ↔ riemannZeta z = 0 := by
          rw [riemannZeta_conj]
          simp
        have hnorm : ‖conj z - (1 / 2 : ℂ)‖ = ‖z - 1 / 2‖ := by
          calc
            _ = ‖conj (z - (1 / 2 : ℂ))‖ := by
              simp only [map_sub, map_div₀, map_one, map_ofNat]
            _ = _ := Complex.norm_conj _
        have horder (h : riemannZeta z = 0) : zeroMass (conj z) = zeroMass z := by
          simpa using (zeta_order_conj (hz.mpr h) hi').symm
        simp only [p, m, indicator_of_mem (show conj z ∈ {z : ℂ | 0 < z.im} from hi'),
          indicator_of_mem (show z ∈ {z : ℂ | z.im < 0} from hi), spectralWeight, hz]
        split
        · rename_i h
          rw [horder h, hnorm]
        · rfl
      · simp [p, m, hi]
    have hinj : Function.Injective (conj : ℂ → ℂ) := star_injective
    exact ((hinj.summable_iff (fun z h ↦ (h ⟨conj z, Complex.conj_conj z⟩).elim)).mpr hp).congr he
  have hr : Summable r := by
    let S := (isCompact_closedBall (2 : ℂ) 2).inter_riemannZetaZeros_finite.toFinset
    apply summable_of_ne_finset_zero (s := S)
    intro z hz
    by_cases h : riemannZeta z = 0 ∧ z.im = 0 ∧ 0 < z.re
    · obtain ⟨hζ, hi, hre⟩ := h
      have hlt : z.re < 1 := lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hζ
      have hnorm : ‖z - (2 : ℂ)‖ ≤ 2 := by
        rw [show z = (z.re : ℂ) from Complex.ext (by simp) (by simpa using hi)]
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith)]
        linarith
      exact (hz (by
        simpa [S, Metric.mem_closedBall, dist_eq_norm, riemannZetaZeros, hζ] using hnorm)).elim
    · by_cases hζ : riemannZeta z = 0
      · exact indicator_of_notMem (fun hz' ↦ h ⟨hζ, hz'⟩) spectralWeight
      · simp [r, spectralWeight, hζ]
  have ht : Summable t := by
    let Z (k : ℕ) : ℂ := -2 * ((k : ℂ) + 1)
    have hZ_re (k : ℕ) : (Z k).re = -2 * ((k : ℝ) + 1) := by
      norm_num [Z, Complex.mul_re]
    have hZ : Function.Injective Z := by
      intro i j h
      have hh := congrArg Complex.re h
      rw [hZ_re, hZ_re] at hh
      exact_mod_cast (show (i : ℝ) = j by linarith)
    have hsub : ∀ z ∉ Set.range Z, t z = 0 := by
      intro z hz
      by_cases h : z.re ≤ 0
      · have h' : riemannZeta z ≠ 0 := fun hζ ↦
          let ⟨k, hk⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h).mp hζ
          hz ⟨k, hk.symm⟩
        simp [t, h, spectralWeight, h']
      · simp [t, h]
    apply (hZ.summable_iff hsub).mp
    have hs : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)^2) := by
      have hp := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hp
    refine Summable.of_nonneg_of_le ?_ ?_ hs
    · intro k
      exact indicator_nonneg (fun _ _ ↦ spectralWeight_nonneg _) _
    · intro k
      have hre : (Z k).re ≤ 0 := by rw [hZ_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hζ : riemannZeta (Z k) = 0 := riemannZeta_neg_two_mul_nat_add_one k
      have ho : zeroMass (Z k) = 1 := by
        simpa [zeroMass, Z] using trivial_multiplicity k
      simp only [Function.comp_apply, t, indicator_of_mem (show Z k ∈ {z : ℂ | z.re ≤ 0} from hre),
        spectralWeight, ite_eq_left hζ, ho]
      have hb : (k : ℝ) + 1 ≤ ‖Z k - 1 / 2‖ := by
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [Complex.sub_re, hZ_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num]
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  refine Summable.of_nonneg_of_le spectralWeight_nonneg (fun z ↦ ?_) (((hp.add hm).add hr).add ht)
  change spectralWeight z ≤ p z + m z + r z + t z
  have hpz : 0 ≤ p z := indicator_nonneg (fun _ _ ↦ spectralWeight_nonneg _) _
  have hmz : 0 ≤ m z := indicator_nonneg (fun _ _ ↦ spectralWeight_nonneg _) _
  have hrz : 0 ≤ r z := indicator_nonneg (fun _ _ ↦ spectralWeight_nonneg _) _
  have htz : 0 ≤ t z := indicator_nonneg (fun _ _ ↦ spectralWeight_nonneg _) _
  rcases lt_trichotomy 0 z.im with hi | hi | hi
  · have he : p z = spectralWeight z := by simp [p, hi]
    linarith
  · by_cases hz : 0 < z.re
    · have he : r z = spectralWeight z := by simp [r, hi.symm, hz]
      linarith
    · have he : t z = spectralWeight z := by simp [t, le_of_not_gt hz]
      linarith
  · have he : m z = spectralWeight z := by simp [m, hi]
    linarith

private theorem Q_outer {x : ℝ} (hl : 1 / 2 ≤ x) (hr : x ≤ 1) :
    Q x = (1 - x)^2 / (2 * x) := by
  rcases hl.eq_or_lt with h | h
  · rw [← h]
    norm_num [Q]
  · rw [Q, ite_eq_right (show ¬ x < 0 by linarith), ite_eq_right h.not_ge, ite_eq_left hr]

/-- The cosine test has four smooth pieces, with quadratic decay on `re z ≤ 1`. -/
theorem cosineAxisTest_transform_decay {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ≤ 1 →
      ‖logTransform (cosineAxisTest n b) z‖ ≤ C / (1 + ‖z - 1 / 2‖)^2 := by
  let c := log (squareCenter n)
  let w := windowRadius n
  let a (j : ℕ) := c - w + (j : ℝ) * w / 2
  let u (y : ℝ) := (y - c) / w
  let G (y : ℝ) := (∏ j ∈ properPrimePowers n, sinc (π * ((y - c) / logRatio n j)) ^ 2) *
    (b * sinc (b * u y))
  have hw : 0 < w := windowRadius_pos n
  have hu : ContDiff ℝ 2 u := (contDiff_id.sub contDiff_const).div_const _
  have hsinc : ContDiff ℝ 2 sinc := smooth_sinc.of_le (by simp)
  have hG : ContDiff ℝ 2 G := by
    have hprod (j : ℕ) :
        ContDiff ℝ 2 (fun y : ℝ ↦ sinc (π * ((y - c) / logRatio n j))^2) :=
      (hsinc.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _))).pow _
    unfold G
    exact (contDiff_prod fun j _ ↦ hprod j).mul
      (contDiff_const.mul (hsinc.comp (contDiff_const.mul hu)))
  have ha : StrictMono a := by
    intro i j hij
    dsimp [a]
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    exact add_lt_add_of_le_of_lt le_rfl
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij' hw) (by norm_num))
  have hA : a 4 = c + w := by dsimp [a]; ring
  have h₀ : 0 ≤ a 0 := by simpa [a, c, w] using (cosineAxisTest_lower_edge_pos hn).le
  apply logTransform_piecewise_decay (cosineAxisTest_continuous n b) ha 4 h₀
  · rw [hA]
    simpa [a, c, w] using cosineAxisTest_support n b
  intro j hj
  rw [uIcc_of_le (ha (Nat.lt_succ_self j)).le]
  have hbox (y : ℝ) (hy : y ∈ Icc (a j) (a (j + 1))) :
      ((j : ℝ) / 2 - 1) ≤ u y ∧ u y ≤ ((j : ℝ) + 1) / 2 - 1 := by
    obtain ⟨hl, hr⟩ := hy
    dsimp [a] at hl hr
    push_cast at hr
    dsimp [u]
    exact ⟨(le_div_iff₀ hw).2 (by nlinarith only [hl]),
      (div_le_iff₀ hw).2 (by nlinarith only [hr])⟩
  have hinner (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v)
      (h : ∀ y ∈ Icc (a j) (a (j + 1)), |u y| = v y ∧ 0 ≤ v y ∧ v y ≤ 1/2) :
      ContDiffOn ℝ 2 (cosineAxisTest n b) (Icc (a j) (a (j + 1))) := by
    have hf : ContDiff ℝ 2 (fun y ↦ (1 - 3 * v y / 2) * G y) :=
      (contDiff_const.sub ((contDiff_const.mul hv).div_const _)).mul hG
    refine hf.contDiffOn.congr ?_
    intro y hy
    obtain ⟨habs, hlo, hhi⟩ := h y hy
    change Q |u y| * _ * _ = (1 - 3 * v y / 2) * G y
    rw [habs, Q, ite_eq_right (not_lt.mpr hlo), ite_eq_left hhi]
    unfold G
    ring
  have houter (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v)
      (h : ∀ y ∈ Icc (a j) (a (j + 1)), |u y| = v y ∧ 1/2 ≤ v y ∧ v y ≤ 1) :
      ContDiffOn ℝ 2 (cosineAxisTest n b) (Icc (a j) (a (j + 1))) := by
    have hf : ContDiffOn ℝ 2 (fun y ↦ (1 - v y)^2 / (2 * v y)) (Icc (a j) (a (j + 1))) :=
      ((contDiff_const.sub hv).pow 2).contDiffOn.div
        (contDiff_const.mul hv).contDiffOn (fun y hy ↦ by linarith [(h y hy).2.1])
    refine (hf.mul hG.contDiffOn).congr ?_
    intro y hy
    obtain ⟨habs, hlo, hhi⟩ := h y hy
    change Q |u y| * _ * _ = (1 - v y)^2 / (2 * v y) * G y
    rw [habs, Q_outer hlo hhi]
    unfold G
    ring
  interval_cases j
  · apply houter (fun y ↦ -u y) hu.neg
    intro y hy
    obtain ⟨hl, hh⟩ := hbox y hy
    exact ⟨abs_of_nonpos (by norm_num at hh; linarith), by norm_num at hh; linarith,
      by norm_num at hl; linarith⟩
  · apply hinner (fun y ↦ -u y) hu.neg
    intro y hy
    obtain ⟨hl, hh⟩ := hbox y hy
    exact ⟨abs_of_nonpos (by norm_num at hh; linarith), by norm_num at hh; linarith,
      by norm_num at hl; linarith⟩
  · apply hinner u hu
    intro y hy
    obtain ⟨hl, hh⟩ := hbox y hy
    exact ⟨abs_of_nonneg (by norm_num at hl; linarith), by norm_num at hl; linarith,
      by norm_num at hh; linarith⟩
  · apply houter u hu
    intro y hy
    obtain ⟨hl, hh⟩ := hbox y hy
    exact ⟨abs_of_nonneg (by norm_num at hl; linarith), by norm_num at hl; linarith,
      by norm_num at hh; linarith⟩

/-- The pole and all zeta zeros have absolutely summable complex weights for the axis test. -/
theorem cosineAxisTest_summable_logResidueNorm {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    Summable (logResidueNorm (cosineAxisTest n b)) := by
  classical
  let F := cosineAxisTest n b
  obtain ⟨C, hC, hW⟩ := cosineAxisTest_transform_decay hn b
  let P (z : ℂ) := if z = 1 then ‖logTransform F 1‖ else 0
  have hP : Summable P := by
    refine summable_of_ne_finset_zero (s := {1}) fun z hz ↦ ?_
    simp [P, show z ≠ 1 by simpa using hz]
  refine Summable.of_nonneg_of_le (fun z ↦ ?_) (fun z ↦ ?_)
    (hP.add (summable_spectralWeight.mul_left C))
  · unfold logResidueNorm
    split_ifs <;> positivity
  · change logResidueNorm F z ≤ P z + C * spectralWeight z
    by_cases h₁ : z = 1
    · subst z
      simp [logResidueNorm, P, spectralWeight, riemannZeta_one_ne_zero]
    by_cases hζ : riemannZeta z = 0
    · simp only [logResidueNorm, P, ite_eq_right h₁, ite_eq_left hζ, zero_add, spectralWeight,
        zeroMass]
      exact (mul_le_mul_of_nonneg_left (hW z (le_of_not_gt fun h ↦
        riemannZeta_ne_zero_of_one_lt_re h hζ)) (Nat.cast_nonneg _)).trans_eq (by ring)
    · simp [logResidueNorm, P, spectralWeight, h₁, hζ]

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.cosineAxisTest_summable_logResidueNorm' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.cosineAxisTest_summable_logResidueNorm
