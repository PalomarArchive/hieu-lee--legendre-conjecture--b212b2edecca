module

public import LegendreConjecture.SquareExplicitFormula
import LegendreConjecture.SquareResidueSum
import LegendreConjecture.SquareTest
import LegendreConjecture.SchwartzDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform sharp explicit-formula error on moving cutoff windows. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open ExactCosineCriterion Real MeasureTheory intervalIntegral
open scoped ContDiff

/-- The square-center identity holds at every nonnegative cutoff under RH. -/
theorem smoothResidual_eq_zero_of_rh_at_cutoff (rh : RiemannHypothesis)
    {η : ℝ → ℝ} (hη : SmoothBump η) {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    smoothResidual η n t = 0 := by
  have hs := guinand_weil (squareTest_smooth hη n t) (squareTest_compact hη n t)
    (squareTest_positive_axis hη hn t)
  rw [squareTest_prime_sum hη n t] at hs
  rw [smoothResidual, ← (pairedZero_sum hη n ht).2]
  linarith only [hs.unique (square_residue_sum rh hη hn ht)]

private theorem abs_integral_kernel_mul_le {f : ℝ → ℝ} {T M t : ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1)) (hM : 0 ≤ M)
    (hbound : ∀ v ∈ Set.Icc (-1) 1, |f v| ≤ M) (hT : 0 < T) (hV : 1 ≤ t * T) :
    |∫ v in (-1 : ℝ)..1, f v * kernel (T * v) t| ≤
      2 * M * (1 + log (t * T)) / T := by
  let r : ℝ := (t * T)⁻¹
  have hVr : 0 < t * T := zero_lt_one.trans_le hV
  have ht : 0 < t := pos_of_mul_pos_left hVr hT.le
  have hr : 0 < r := inv_pos.mpr hVr
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hV
  have hp : (1 : ℝ) ≤ π := by linarith only [pi_gt_three]
  let F (v : ℝ) := f v * kernel (T * v) t
  have hc : ContinuousOn F (Set.Icc (-1) 1) := by
    apply hf.mul
    unfold kernel
    fun_prop
  have hInt {u v : ℝ} (hu : -1 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
      IntervalIntegrable F volume u v :=
    (hc.mono (Set.Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  have houter (v : ℝ) (hv : v ∈ Set.Icc (-1) 1) (hv0 : v ≠ 0) :
      |F v| ≤ (M / T) * (|v|⁻¹) := by
    have hvpos : 0 < |v| := abs_pos.mpr hv0
    dsimp [F]
    rw [kernel_eq_sin_div (mul_ne_zero hT.ne' hv0), abs_mul, abs_div, abs_mul, abs_mul,
      abs_of_pos pi_pos, abs_of_pos hT]
    have hd : 0 < T * |v| := mul_pos hT hvpos
    have hpd : T * |v| ≤ π * (T * |v|) := le_mul_of_one_le_left hd.le hp
    calc
      |f v| * (|sin (t * (T * v))| / (π * (T * |v|))) ≤ M * (1 / (T * |v|)) :=
        mul_le_mul (hbound v hv) (div_le_div₀ zero_le_one (abs_sin_le_one _) hd hpd)
          (by positivity) hM
      _ = _ := by field_simp
  have hmid : |∫ v in -r..r, F v| ≤ 2 * M / T := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ (M * t) * |r - (-r)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro v hv
        rw [Set.uIoc_of_le (by linarith only [hr])] at hv
        have hvr : v ∈ Set.Icc (-1) 1 := by
          rcases hv with ⟨hv₁, hv₂⟩
          exact ⟨by linarith only [hr1, hv₁], hv₂.trans hr1⟩
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, kernel, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ t / π)]
        have hk : (t / π) * |sinc (t * (T * v))| ≤ t :=
          (mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _)).trans (div_le_self ht.le hp)
        exact mul_le_mul (hbound v hvr) hk (by positivity) hM
      _ = _ := by
        rw [abs_of_nonneg (by linarith only [hr])]
        dsimp only [r]
        field_simp
        ring
  have hright : |∫ v in r..1, F v| ≤ M / T * log (t * T) := by
    have hF := hInt (by linarith only [hr]) hr1 le_rfl
    have hi : ContinuousOn (fun v : ℝ ↦ v⁻¹) (Set.Icc r 1) :=
      continuousOn_inv₀.mono (fun _ hv ↦ (hr.trans_le hv.1).ne')
    have hfi := hi.intervalIntegrable_of_Icc (μ := volume) hr1
    calc
      _ ≤ ∫ v in r..1, |F v| := abs_integral_le_integral_abs hr1
      _ ≤ ∫ v : ℝ in r..1, M / T * v⁻¹ := by
        apply integral_mono_on hr1 hF.abs (hfi.const_mul _)
        intro v hv
        have hv0 := hr.trans_le hv.1
        simpa only [abs_of_pos hv0] using houter v ⟨by linarith only [hv0], hv.2⟩ hv0.ne'
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr zero_lt_one,
          one_div, inv_inv]
  have hleft : |∫ v in (-1 : ℝ)..-r, F v| ≤ M / T * log (t * T) := by
    have huv : (-1 : ℝ) ≤ -r := neg_le_neg hr1
    have hF := hInt le_rfl huv (by linarith only [hr])
    have hi : ContinuousOn (fun v : ℝ ↦ v⁻¹) (Set.Icc (-1) (-r)) :=
      continuousOn_inv₀.mono (fun _ hv ↦ (hv.2.trans_lt (neg_neg_of_pos hr)).ne)
    have hfi := hi.intervalIntegrable_of_Icc (μ := volume) huv
    calc
      _ ≤ ∫ v in (-1 : ℝ)..-r, |F v| := abs_integral_le_integral_abs huv
      _ ≤ ∫ v : ℝ in (-1)..-r, -(M / T) * v⁻¹ := by
        apply integral_mono_on huv hF.abs (hfi.const_mul _)
        intro v hv
        have hv0 := hv.2.trans_lt (neg_neg_of_pos hr)
        simpa only [abs_of_neg hv0, inv_neg, mul_neg, neg_mul] using
          houter v ⟨hv.1, by linarith only [hv0]⟩ hv0.ne
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          integral_inv_of_neg (by norm_num) (neg_neg_of_pos hr), neg_div_neg_eq, div_one,
          show log r = -log (t * T) by exact log_inv _]
        ring
  change |∫ v in (-1 : ℝ)..1, F v| ≤ _
  have hli := hInt le_rfl (neg_le_neg hr1) (by linarith only [hr])
  have hmi := hInt (neg_le_neg hr1) (by linarith only [hr]) hr1
  have hri := hInt (by linarith only [hr]) hr1 le_rfl
  rw [← integral_add_adjacent_intervals (hli.trans hmi) hri,
    ← integral_add_adjacent_intervals hli hmi]
  calc
    _ ≤ (|∫ v in (-1 : ℝ)..-r, F v| + |∫ v in -r..r, F v|) + |∫ v in r..1, F v| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (M / T * log (t * T) + 2 * M / T) + M / T * log (t * T) :=
      add_le_add (add_le_add hleft hmid) hright
    _ = _ := by ring

private theorem moving_trivialContribution_bound {η : ℝ → ℝ} (hη : SmoothBump η)
    {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 1 / 2 ≤ t) :
    |trivialContribution η n t| ≤ 4 * log (t * height n + 10) / height n := by
  let u (v : ℝ) := log (squareCenter n) + v
  let d (v : ℝ) := exp (2 * u v) - 1
  let f (v : ℝ) := η v * (exp (-u v / 2) / d v)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnSq : 0 < (n : ℝ) ^ 2 := by positivity
  have hc : 0 < squareCenter n := by unfold squareCenter; positivity
  have hT : 0 < height n := by unfold height; positivity
  have hV : 1 ≤ t * height n := by
    have hv := mul_le_mul_of_nonneg_right ht hT.le
    unfold height at hv ⊢
    linarith only [hv, hnR]
  have hbase : (n : ℝ) + 1 ≤ squareCenter n / 3 := by
    have hfour := mul_le_mul_of_nonneg_left hnR hn0
    unfold squareCenter
    nlinarith only [hfour, hnR]
  have hden (v : ℝ) (hv : v ∈ Set.Icc (-1) 1) : 0 ≤ u v ∧ (n : ℝ) ^ 2 ≤ d v := by
    have hexp : (n : ℝ) + 1 ≤ exp (u v) := by
      calc
        _ ≤ squareCenter n / 3 := hbase
        _ ≤ squareCenter n / exp 1 :=
          div_le_div_of_nonneg_left hc.le (exp_pos 1) exp_one_lt_three.le
        _ = exp (u (-1)) := by
          dsimp only [u]
          rw [exp_add, exp_log hc, exp_neg, div_eq_mul_inv]
        _ ≤ _ := exp_le_exp.mpr (add_le_add le_rfl hv.1)
    refine ⟨one_le_exp_iff.mp (by linarith only [hexp, hnR]), ?_⟩
    have hsquare := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) + 1 by positivity) hexp 2
    dsimp only [d]
    rw [two_mul, exp_add, ← pow_two]
    nlinarith only [hsquare, hnR]
  have hf : ContinuousOn f (Set.Icc (-1) 1) := by
    have hd : Continuous d := by dsimp only [d, u]; fun_prop
    have hu : Continuous (fun v ↦ exp (-u v / 2)) := by dsimp only [u]; fun_prop
    exact hη.smooth.continuous.continuousOn.mul
      (hu.continuousOn.div hd.continuousOn fun v hv ↦ (hnSq.trans_le (hden v hv).2).ne')
  have hbound (v : ℝ) (hv : v ∈ Set.Icc (-1) 1) : |f v| ≤ 1 / (n : ℝ) ^ 2 := by
    obtain ⟨hu, hd⟩ := hden v hv
    have hdp := hnSq.trans_le hd
    dsimp only [f]
    rw [abs_mul, abs_div, abs_of_nonneg (hη.nonneg v), abs_of_pos (exp_pos _), abs_of_pos hdp]
    calc
      _ ≤ 1 * (1 / (n : ℝ) ^ 2) := mul_le_mul (hη.le_one v)
        (div_le_div₀ zero_le_one (exp_le_one_iff.mpr (by linarith only [hu])) hnSq hd)
        (by positivity) zero_le_one
      _ = _ := one_mul _
  have heq : trivialContribution η n t = ∫ v in (-1 : ℝ)..1, f v * kernel (height n * v) t := by
    unfold trivialContribution
    congr 1
    funext v
    dsimp only [f, d, u]
    ring
  rw [heq]
  refine (abs_integral_kernel_mul_le hf (by positivity) hbound hT hV).trans ?_
  have hlog : 1 ≤ log (t * height n + 10) := (le_log_iff_exp_le (by linarith only [hV])).2
    (by linarith only [hV, exp_one_lt_three])
  have hlog' := log_le_log (zero_lt_one.trans_le hV)
    (show t * height n ≤ t * height n + 10 by linarith)
  have hnum : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := (div_le_one hnSq).2 (by nlinarith only [hnR])
  apply div_le_div_of_nonneg_right _ hT.le
  calc
    _ ≤ 2 * 1 * (1 + log (t * height n)) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by linarith only [log_nonneg hV])
    _ ≤ _ := by linarith only [hlog, hlog']

/-- A bump-dependent logarithmic sharpening error, uniform in the upper zero cutoff. -/
theorem sharpResidual_moving_bound_of_rh (rh : RiemannHypothesis)
    {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ), 4 ≤ n → ∀ t : ℝ, 1 / 2 ≤ t →
      |sharpResidual η n t| ≤ A * log (t * height n + 10) / height n := by
  obtain ⟨A, hA, hs⟩ := hη.soft_bound
  have hd : ContDiff ℝ ∞ (poleProfile η) := hη.smooth.mul (by fun_prop)
  have hsup : ∀ v, 1 ≤ |v| → poleProfile η v = 0 := by
    intro v hv
    simp [poleProfile, hη.support v hv]
  have hc : poleProfile η 0 = 1 := by simp [poleProfile, hη.center]
  obtain ⟨hφ, hmass, hm⟩ := cosine_density_moments hd hsup hc
  obtain ⟨B, hB, hp⟩ := poleContribution_error hd.continuous hφ hmass hm
  refine ⟨B + 4 + 2 * A, by positivity, ?_⟩
  intro n hn t ht
  have ht0 : 0 ≤ t := by linarith only [ht]
  have hT : 0 < height n := by unfold height; positivity
  let V := t * height n
  let Z := softC (cosineDensity η) n V - C n V
  have hV : 0 ≤ V := mul_nonneg ht0 hT.le
  have hlog : 1 ≤ log (V + 10) := (le_log_iff_exp_le (by linarith only [hV])).2
    (by linarith only [hV, exp_one_lt_three])
  have hz : |2 * Z / height n| ≤ 2 * A * log (V + 10) / height n := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hT, mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hs n V hV).2 (by norm_num)) hT.le
  have hP : |poleContribution (poleProfile η) n t - 1| ≤ B / height n := by
    simpa only [one_mul] using hp n t ht0 1 zero_le_one le_rfl
      (show 1 ≤ 2 * t by linarith only [ht])
  have heq : sharpResidual η n t = -(poleContribution (poleProfile η) n t - 1) +
      (trivialContribution η n t + 2 * Z / height n) := by
    rw [← sub_zero (sharpResidual η n t), ← smoothResidual_eq_zero_of_rh_at_cutoff rh hη hn ht0]
    unfold sharpResidual smoothResidual Z V
    ring
  rw [heq]
  calc
    _ ≤ |poleContribution (poleProfile η) n t - 1| +
        (|trivialContribution η n t| + |2 * Z / height n|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      exact add_le_add le_rfl (abs_add_le _ _)
    _ ≤ B * log (V + 10) / height n +
        (4 * log (V + 10) / height n + 2 * A * log (V + 10) / height n) :=
      add_le_add (hP.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right hB.le hlog) hT.le))
        (add_le_add (moving_trivialContribution_bound hη hn ht) hz)
    _ = _ := by dsimp only [V]; ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.sharpResidual_moving_bound_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sharpResidual_moving_bound_of_rh
