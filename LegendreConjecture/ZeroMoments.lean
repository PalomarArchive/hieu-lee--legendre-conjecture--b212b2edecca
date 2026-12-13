module

public import LegendreConjecture.Frontier.SquarePsi
public import LegendreConjecture.GuinandWeil
import LegendreConjecture.TrivialMultiplicity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Guinand–Weil reduces eventual Legendre to bounds on short-interval sums over the
nontrivial zeros. A square interval without a prime creates a large zero sum at every
integer center in its left half, giving a lower bound on each positive block moment. -/

public section

namespace LegendreConjecture.OneSidedZeros

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open Filter MeasureTheory Real
open scoped Asymptotics ContDiff

/-- A smooth weight in the unit interval with positive mass. -/
structure UnitBump (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ v, 0 ≤ φ v
  le_one : ∀ v, φ v ≤ 1
  support : ∀ v, φ v ≠ 0 → v ∈ Set.Ioo (0 : ℝ) 1
  integral_pos : 0 < ∫ v, φ v

theorem exists_unitBump : ∃ φ, UnitBump φ := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨f, ⟨f.contDiff, f.nonneg', fun _ ↦ f.le_one, ?_, f.integral_pos⟩⟩
  intro v hv
  have hball : v ∈ Function.support f := hv
  rw [f.support_eq, Metric.mem_ball, Real.dist_eq] at hball
  have h := abs_lt.mp hball
  change -(1 / 4 : ℝ) < v - 1 / 2 ∧ v - 1 / 2 < 1 / 4 at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The test in log coordinates for a bump at center `x` and scale `H`. -/
@[expose] noncomputable def zeroTest (φ : ℝ → ℝ) (x H y : ℝ) : ℝ :=
  exp (y / 2) * φ ((exp y - x) / H)

open scoped Classical in
/-- Sum over the nontrivial zeros, with multiplicity, of the transform's real part. -/
@[expose] noncomputable def nontrivialZeroSum (φ : ℝ → ℝ) (x H : ℝ) : ℝ :=
  ∑' z : ℂ, if riemannZeta z = 0 ∧ z ∉ Set.range (fun k : ℕ ↦ -2 * ((k : ℂ) + 1)) then
    (analyticOrderNatAt riemannZeta z : ℝ) * (logTransform (zeroTest φ x H) z).re else 0

/-- Sum of the transform's real parts at the negative even integers. -/
@[expose] noncomputable def trivialZeroPart (φ : ℝ → ℝ) (x H : ℝ) : ℝ :=
  ∑' k : ℕ, (logTransform (zeroTest φ x H) (-2 * ((k : ℂ) + 1))).re

private theorem mem_window_of_bump_ne {φ : ℝ → ℝ} (hφ : UnitBump φ) {x H t : ℝ}
    (hH : 0 < H) (ht : φ ((t - x) / H) ≠ 0) : x < t ∧ t < x + H := by
  have h := hφ.support _ ht
  exact ⟨by linarith [(div_pos_iff_of_pos_right hH).mp h.1],
    by linarith [(div_lt_iff₀ hH).mp h.2]⟩

private theorem zeroTest_support {φ : ℝ → ℝ} (hφ : UnitBump φ) {x H : ℝ}
    (hx : 0 < x) (hH : 0 < H) :
    Function.support (zeroTest φ x H) ⊆ Set.Ioc (log x) (log (x + H)) := by
  intro y hy
  have h := mem_window_of_bump_ne hφ hH (right_ne_zero_of_mul hy)
  exact ⟨(log_lt_iff_lt_exp hx).2 h.1, ((lt_log_iff_exp_lt (add_pos hx hH)).2 h.2).le⟩

private theorem zeroTest_smooth {φ : ℝ → ℝ} (hφ : UnitBump φ) (x H : ℝ) :
    ContDiff ℝ ∞ (zeroTest φ x H) := by
  unfold zeroTest
  exact (contDiff_exp.comp (contDiff_id.div_const 2)).mul
    (hφ.smooth.comp ((contDiff_exp.sub contDiff_const).div_const H))

private theorem zeroTest_compact {φ : ℝ → ℝ} (hφ : UnitBump φ) {x H : ℝ}
    (hx : 0 < x) (hH : 0 < H) : HasCompactSupport (zeroTest φ x H) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((zeroTest_support hφ hx hH).trans Set.Ioc_subset_Icc_self)

private theorem zeroTest_transform_re {φ : ℝ → ℝ} (hφ : UnitBump φ) {x H : ℝ}
    (hx : 0 < x) (hH : 0 < H) (s : ℂ) :
    (logTransform (zeroTest φ x H) s).re =
      ∫ y, exp (s.re * y) * cos (s.im * y) * φ ((exp y - x) / H) := by
  let F (y : ℝ) : ℂ := Complex.exp ((s - 1 / 2) * y) * zeroTest φ x H y
  have hsmooth := (zeroTest_smooth hφ x H).continuous
  have hF : Continuous F := by unfold F; fun_prop
  have hFI : Integrable F := hF.integrable_of_hasCompactSupport
    (((zeroTest_compact hφ hx hH).comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left)
  change (∫ y, F y).re = _
  have hre : (∫ y, F y).re = ∫ y, (F y).re := (integral_re hFI).symm
  rw [hre]
  apply integral_congr_ae
  filter_upwards with y
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp only [F, hhalf, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.exp_re, mul_zero, sub_zero, zero_add, zeroTest]
  rw [← mul_assoc, mul_right_comm (exp _) _ (exp _), ← exp_add,
    show (s.re - 1 / 2) * y + y / 2 = s.re * y by ring]

private theorem zeroTest_transform_pole {φ : ℝ → ℝ} (hφ : UnitBump φ) {x H : ℝ}
    (hx : 0 < x) (hH : 0 < H) :
    (logTransform (zeroTest φ x H) 1).re = H * (∫ v, φ v) := by
  rw [zeroTest_transform_re hφ hx hH]
  simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, cos_zero, mul_one]
  rw [show (∫ y, exp y * φ ((exp y - x) / H)) = ∫ t in Set.Ioi (0 : ℝ), φ ((t - x) / H) by
    simpa only [smul_eq_mul] using (integral_comp_exp (fun t ↦ φ ((t - x) / H)))]
  have hzero (t : ℝ) (ht : t ∉ Set.Ioi (0 : ℝ)) : φ ((t - x) / H) = 0 := by
    by_contra h
    exact ht (hx.trans (mem_window_of_bump_ne hφ hH h).1)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [integral_sub_right_eq_self (fun t ↦ φ (t / H)) x, Measure.integral_comp_div,
    abs_of_pos hH, smul_eq_mul]

private theorem norm_trivial_term_le {φ : ℝ → ℝ} (hφ : UnitBump φ) {x H : ℝ}
    (hx : 2 ≤ x) (hH : 0 < H) (hHx : H ≤ x) (k : ℕ) :
    ‖(logTransform (zeroTest φ x H) (-2 * ((k : ℂ) + 1))).re‖ ≤
      (1 / 4 : ℝ) ^ (k + 1) := by
  have hxpos : 0 < x := by linarith
  have hlog : log x ≤ log (x + H) := log_le_log hxpos (by linarith)
  have hlen : log (x + H) - log x ≤ 1 := by
    rw [← log_div (add_pos hxpos hH).ne' hxpos.ne']
    exact (log_le_sub_one_of_pos (div_pos (add_pos hxpos hH) hxpos)).trans
      (by linarith [(div_le_iff₀ hxpos).2 (show x + H ≤ 2 * x by linarith)])
  rw [zeroTest_transform_re hφ hxpos hH]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
    Complex.one_re, Complex.one_im, neg_zero, zero_add, mul_zero, zero_mul, sub_zero,
    cos_zero, mul_one]
  let g (y : ℝ) := exp (-2 * ((k : ℝ) + 1) * y) * φ ((exp y - x) / H)
  change ‖∫ y, g y‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioc (log x) (log (x + H))) (f := g) (fun y hy ↦ by
      have hz : φ ((exp y - x) / H) = 0 := by
        by_contra hn
        exact hy (zeroTest_support hφ hxpos hH (mul_ne_zero (exp_ne_zero _) hn))
      simp [g, hz])]
  calc
    _ ≤ (1 / 4 : ℝ) ^ (k + 1) * volume.real (Set.Ioc (log x) (log (x + H))) := by
      apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      intro y hy
      rw [Real.norm_of_nonneg (mul_nonneg (exp_nonneg _) (hφ.nonneg _))]
      calc
        _ ≤ exp (-2 * ((k : ℝ) + 1) * y) :=
          mul_le_of_le_one_right (exp_nonneg _) (hφ.le_one _)
        _ ≤ exp ((↑(k + 1) : ℝ) * (-2 * log 2)) := by
          have hy₂ : log 2 ≤ y := (log_le_log (by norm_num) hx).trans hy.1.le
          apply exp_le_exp.mpr
          rw [Nat.cast_add, Nat.cast_one]
          calc
            _ ≤ -2 * ((k : ℝ) + 1) * log 2 :=
              mul_le_mul_of_nonpos_left hy₂
                (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
            _ = _ := by ring
        _ = _ := by
          rw [exp_nat_mul, show -2 * log 2 = -(2 * log 2) by ring,
            exp_neg, show (2 : ℝ) * log 2 = (↑(2 : ℕ) : ℝ) * log 2 by norm_num,
            exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
          norm_num
    _ ≤ _ := by
      rw [volume_real_Ioc_of_le hlog]
      exact mul_le_of_le_one_right (by positivity) hlen

private theorem summable_trivial_terms {φ : ℝ → ℝ} (hφ : UnitBump φ) {x H : ℝ}
    (hx : 2 ≤ x) (hH : 0 < H) (hHx : H ≤ x) :
    Summable fun k : ℕ ↦ ‖(logTransform (zeroTest φ x H) (-2 * ((k : ℂ) + 1))).re‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_trivial_term_le hφ hx hH hHx) ?_
  simpa only [pow_succ] using
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)).mul_right
      (1 / 4 : ℝ)

/-- The trivial zeros contribute at most one in absolute value. -/
theorem abs_trivialZeroPart_le {φ : ℝ → ℝ} (hφ : UnitBump φ) {x H : ℝ} (hx : 2 ≤ x)
    (hH : 0 < H) (hHx : H ≤ x) : |trivialZeroPart φ x H| ≤ 1 := by
  have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)
  have hs := summable_trivial_terms hφ hx hH hHx
  rw [← Real.norm_eq_abs, trivialZeroPart]
  calc
    _ ≤ ∑' k : ℕ, ‖(logTransform (zeroTest φ x H) (-2 * ((k : ℂ) + 1))).re‖ :=
      norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) :=
      hs.tsum_le_tsum (norm_trivial_term_le hφ hx hH hHx)
        (by simpa only [pow_succ] using hg.mul_right (1 / 4 : ℝ))
    _ ≤ 1 := by
      simp only [pow_succ, hg.tsum_mul_right]
      rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)]
      norm_num

private theorem zeroTest_prime_term {φ : ℝ → ℝ} (x H : ℝ) (m : ℕ) :
    vonMangoldt m / sqrt m * zeroTest φ x H (log m) =
      vonMangoldt m * φ ((m - x) / H) := by
  by_cases hm : m = 0
  · simp [hm]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hroot : exp (log m / 2) = sqrt m := by
    rw [← log_sqrt hmpos.le, exp_log (sqrt_pos.mpr hmpos)]
  rw [zeroTest, hroot, exp_log hmpos, ← mul_assoc, div_mul_cancel₀ _ (sqrt_pos.mpr hmpos).ne']

/-- Exact explicit formula for the smoothed short-interval sum. -/
theorem smoothed_explicit_formula {φ : ℝ → ℝ} (hφ : UnitBump φ) {x H : ℝ}
    (hx : 2 ≤ x) (hH : 0 < H) (hHx : H ≤ x) :
    ∑' m : ℕ, vonMangoldt m * φ ((m - x) / H) =
      H * (∫ v, φ v) - trivialZeroPart φ x H - nontrivialZeroSum φ x H := by
  classical
  have hxpos : 0 < x := by linarith
  let W := logTransform (zeroTest φ x H)
  let T (k : ℕ) : ℂ := -2 * ((k : ℂ) + 1)
  let P (z : ℂ) := if z = 1 then (W 1).re else 0
  let A (z : ℂ) := if z ∈ Set.range T then (W z).re else 0
  let U (z : ℂ) := if riemannZeta z = 0 ∧ z ∉ Set.range T then
    (analyticOrderNatAt riemannZeta z : ℝ) * (W z).re else 0
  have hT : Function.Injective T := by
    intro k j h
    dsimp only [T] at h
    exact_mod_cast add_right_cancel (mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h)
  have hne (k : ℕ) : T k ≠ 1 := by
    intro he
    have h := congrArg Complex.re he
    simp [T] at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp : HasSum P (W 1).re := hasSum_ite_eq (1 : ℂ) (W 1).re
  have ha : HasSum A (trivialZeroPart φ x H) := by
    apply (hT.hasSum_iff (fun z hz ↦ ite_eq_right hz)).mp
    have he : A ∘ T = fun k ↦ (W (T k)).re := by
      ext k
      exact ite_eq_left ⟨k, rfl⟩
    rw [he]
    exact (summable_trivial_terms hφ hx hH hHx).of_norm.hasSum
  have hr := guinand_weil (zeroTest_smooth hφ x H) (zeroTest_compact hφ hxpos hH)
    (fun y hy ↦ by
      by_contra hn
      have h := (zeroTest_support hφ hxpos hH hn).1
      exact (not_lt_of_ge (hy.trans (log_nonneg (by linarith)))) h)
  simp_rw [zeroTest_prime_term] at hr
  have hsplit (z : ℂ) : P z - A z - realResidue W z = U z := by
    by_cases ht : z ∈ Set.range T
    · obtain ⟨k, rfl⟩ := ht
      have hz : riemannZeta (T k) = 0 := riemannZeta_neg_two_mul_nat_add_one k
      have hm : analyticOrderNatAt riemannZeta (T k) = 1 := trivial_multiplicity k
      simp [P, A, U, realResidue, hne k, hz, hm]
    · rw [show A z = 0 from ite_eq_right ht]
      by_cases h1 : z = 1
      · subst z
        simp [P, U, realResidue, riemannZeta_one_ne_zero]
      · simp only [U, ht, not_false_eq_true, and_true]
        by_cases hz : riemannZeta z = 0 <;> simp [P, realResidue, h1, hz]
  have hu := ((hp.sub ha).sub hr).congr_fun fun z ↦ (hsplit z).symm
  have hsum := hu.tsum_eq
  change nontrivialZeroSum φ x H = _ at hsum
  have hpole : (W 1).re = _ := zeroTest_transform_pole hφ hxpos hH
  linarith only [hsum, hpole]

/-- Under RH, the weighted contribution of a nonreal zero is a cosine integral. -/
theorem zeroContribution_eq_cosine_of_riemannHypothesis (rh : RiemannHypothesis)
    {φ : ℝ → ℝ} (hφ : UnitBump φ) {x H : ℝ} (hx : 0 < x) (hH : 0 < H) {z : ℂ}
    (hz : riemannZeta z = 0) (hi : z.im ≠ 0) :
    (analyticOrderNatAt riemannZeta z : ℝ) * (logTransform (zeroTest φ x H) z).re =
      (analyticOrderNatAt riemannZeta z : ℝ) * ∫ y, cos (z.im * y) * zeroTest φ x H y := by
  have hre := rh z hz (by rintro ⟨k, hk⟩; rw [hk] at hi; simp at hi)
    (by rintro rfl; exact riemannZeta_one_ne_zero hz)
  rw [zeroTest_transform_re hφ hx hH, hre]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [zeroTest, show (1 / 2 : ℝ) * y = y / 2 by ring]
  ring

private theorem smoothed_prime_sum_le_of_empty {φ : ℝ → ℝ} (hφ : UnitBump φ) {n x : ℕ}
    (hn : 0 < n) (hempty : primesBetweenSquares n = ∅) (hlo : n ^ 2 ≤ x) (hhi : x ≤ n ^ 2 + n) :
    ∑' m : ℕ, vonMangoldt m * φ ((m - (x : ℝ)) / n) ≤ squarePrimePowerBudget n := by
  classical
  let S := (Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m ↦ ¬ m.Prime)
  rw [tsum_eq_sum (s := S)]
  · exact (Finset.sum_le_sum fun m _ ↦
      mul_le_of_le_one_right vonMangoldt_nonneg (hφ.le_one _)).trans
      (sum_vonMangoldt_nonprime_between_squares_le n)
  · intro m hm
    by_contra hz
    obtain ⟨hmlo, hmhi⟩ := mem_window_of_bump_ne hφ
      (by exact_mod_cast hn : (0 : ℝ) < n) (right_ne_zero_of_mul hz)
    have hmlo' : x < m := by exact_mod_cast hmlo
    have hmhi' : m < x + n := by exact_mod_cast hmhi
    have hm₁ : n ^ 2 < m := hlo.trans_lt hmlo'
    have hm₂ : m ≤ n ^ 2 + 2 * n := by omega
    refine hm (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hm₁, hm₂⟩, fun hprime ↦ ?_⟩)
    have hmem : m ∈ primesBetweenSquares n := mem_primesBetweenSquares.2
      ⟨⟨hm₁, by nlinarith only [hm₂]⟩, hprime⟩
    simp [hempty] at hmem

/-- An empty square interval forces a large zero sum at every center of its left half. -/
theorem eventually_nontrivialZeroSum_ge_of_empty {φ : ℝ → ℝ} (hφ : UnitBump φ) :
    ∀ᶠ n : ℕ in atTop, primesBetweenSquares n = ∅ → ∀ x : ℕ, n ^ 2 ≤ x → x ≤ n ^ 2 + n →
      (∫ v, φ v) / 2 * n ≤ nontrivialZeroSum φ x n := by
  let c := (∫ v, φ v) / 4
  have hc : 0 < c := div_pos hφ.integral_pos (by norm_num)
  have hbudget := squarePrimePowerBudget_isLittleO.def hc
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge := hnat.eventually (eventually_ge_atTop c⁻¹)
  filter_upwards [hbudget, hlarge, eventually_ge_atTop (2 : ℕ)] with n hb hl hn
  intro hempty x hx₁ hx₂
  have hx : 2 ≤ x := hn.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans hx₁)
  have hnx : n ≤ x := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans hx₁
  have hnp : 0 < n := by omega
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hnpR : (0 : ℝ) < n := by exact_mod_cast hnp
  have hnxR : (n : ℝ) ≤ x := by exact_mod_cast hnx
  have hf := smoothed_explicit_formula hφ hxR hnpR hnxR
  have ht := abs_trivialZeroPart_le hφ hxR hnpR hnxR
  have hp := smoothed_prime_sum_le_of_empty hφ hnp hempty hx₁ hx₂
  have hb' : squarePrimePowerBudget n ≤ c * n :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hb)
  have hl' : 1 ≤ c * n :=
    (mul_inv_cancel₀ hc.ne').symm.le.trans (mul_le_mul_of_nonneg_left hl hc.le)
  dsimp only [c] at hb' hl'
  linarith only [hf, (abs_le.mp ht).2, hp, hb', hl']

/-- One center with a small zero sum in each sufficiently large interval suffices. -/
theorem eventuallyLegendre_of_nontrivialZeroSum_lt {φ : ℝ → ℝ} (hφ : UnitBump φ)
    (h : ∀ᶠ n : ℕ in atTop, ∃ x : ℕ, n ^ 2 ≤ x ∧ x ≤ n ^ 2 + n ∧
      nontrivialZeroSum φ x n < (∫ v, φ v) / 2 * n) : EventuallyLegendre := by
  filter_upwards [h, eventually_nontrivialZeroSum_ge_of_empty hφ] with n hx hbound
  by_contra hnone
  have hempty : primesBetweenSquares n = ∅ :=
    Finset.eq_empty_iff_forall_notMem.2 fun p hp ↦ hnone ⟨p, mem_primesBetweenSquares.1 hp⟩
  obtain ⟨x, hx₁, hx₂, hsmall⟩ := hx
  exact hsmall.not_ge (hbound hempty x hx₁ hx₂)

/-- The absolute moment of the zero sums for centers in `[X, 3 * X)`. -/
@[expose] noncomputable def zeroBlockMoment (φ : ℝ → ℝ) (q : ℝ) (X : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico X (3 * X), |nontrivialZeroSum φ x (Nat.sqrt X)| ^ q

/-- A sufficiently small positive moment of the nontrivial zero sums forces eventual Legendre. -/
theorem eventuallyLegendre_of_zeroBlockMoment_isLittleO {φ : ℝ → ℝ} (hφ : UnitBump φ)
    {q : ℝ} (hq : 0 < q)
    (h : zeroBlockMoment φ q =o[atTop] fun X : ℕ ↦ (X : ℝ) ^ ((q + 1) / 2)) :
    EventuallyLegendre := by
  apply eventuallyLegendre_of_nontrivialZeroSum_lt hφ
  let c := (∫ v, φ v) / 2
  have hc : 0 < c := div_pos hφ.integral_pos (by norm_num)
  have hcp : 0 < c ^ q := Real.rpow_pos_of_pos hc _
  have hsq : Tendsto (fun n : ℕ ↦ n ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hsmall := hsq.eventually (h.def (show 0 < c ^ q / 2 by positivity))
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ)] with n hb hn
  by_contra hnone
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : ((n ^ 2 : ℕ) : ℝ) ^ ((q + 1) / 2) = (n : ℝ) ^ (q + 1) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hnR.le, show (↑(2 : ℕ) : ℝ) = 2 by norm_num,
      show 2 * ((q + 1) / 2) = q + 1 by ring]
  change ‖zeroBlockMoment φ q (n ^ 2)‖ ≤ c ^ q / 2 * ‖_‖ at hb
  rw [hp, Real.norm_of_nonneg (Real.rpow_nonneg hnR.le _)] at hb
  let S := Finset.Icc (n ^ 2) (n ^ 2 + n)
  have hS : S ⊆ Finset.Ico (n ^ 2) (3 * n ^ 2) := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.1 hx
    have hn₂ : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
    exact Finset.mem_Ico.2 ⟨hl, by omega⟩
  have hcard : (n : ℝ) ≤ S.card := by
    exact_mod_cast (show n ≤ S.card by dsimp [S]; rw [Nat.card_Icc]; omega)
  have hlow : c ^ q * (n : ℝ) ^ (q + 1) ≤ zeroBlockMoment φ q (n ^ 2) := calc
    _ = (n : ℝ) * (c * n) ^ q := by
      rw [Real.rpow_add hnR, Real.rpow_one, Real.mul_rpow hc.le hnR.le]
      ring
    _ ≤ (S.card : ℝ) * (c * n) ^ q :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
    _ = ∑ _x ∈ S, (c * n) ^ q := by simp
    _ ≤ ∑ x ∈ S, |nontrivialZeroSum φ x n| ^ q := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.1 hx
      have hlarge : c * n ≤ nontrivialZeroSum φ x n :=
        le_of_not_gt fun hlt ↦ hnone ⟨x, hl, hu, hlt⟩
      exact Real.rpow_le_rpow (mul_nonneg hc.le hnR.le) (hlarge.trans (le_abs_self _)) hq.le
    _ ≤ _ := by
      rw [zeroBlockMoment, Nat.sqrt_eq']
      exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hupper := (le_abs_self (zeroBlockMoment φ q (n ^ 2))).trans
    (by simpa only [Real.norm_eq_abs] using hb)
  nlinarith only [hlow, hupper, mul_pos hcp (Real.rpow_pos_of_pos hnR (q + 1))]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.exists_unitBump' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exists_unitBump

/-- info: 'LegendreConjecture.OneSidedZeros.smoothed_explicit_formula' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.smoothed_explicit_formula

/-- info: 'LegendreConjecture.OneSidedZeros.abs_trivialZeroPart_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.abs_trivialZeroPart_le

/-- info: 'LegendreConjecture.OneSidedZeros.zeroContribution_eq_cosine_of_riemannHypothesis'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeroContribution_eq_cosine_of_riemannHypothesis

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_nontrivialZeroSum_ge_of_empty'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_nontrivialZeroSum_ge_of_empty

/-- info: 'LegendreConjecture.OneSidedZeros.eventuallyLegendre_of_nontrivialZeroSum_lt'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventuallyLegendre_of_nontrivialZeroSum_lt

/-- info: 'LegendreConjecture.OneSidedZeros.eventuallyLegendre_of_zeroBlockMoment_isLittleO'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventuallyLegendre_of_zeroBlockMoment_isLittleO
