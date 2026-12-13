module

public import LegendreConjecture.WeightDeletion
public import LegendreConjecture.ZetaHalfPlane
public import LegendreConjecture.ZetaPrincipalPart
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# An analytic barrier for dyadic deletion

The part of the von Mangoldt weight deleted in dyadic square intervals has an absolutely
convergent L-series on `Re s > 1/2`. Deletion preserves the pole and analytic remainder
that RH gives on this half-plane.
-/

@[expose] public section

namespace LegendreConjecture

open ArithmeticFunction Filter OneSidedZeros
open scoped Topology

/-- A pole at one with an analytic remainder on `Re s > 1/2`. -/
def HalfPlaneRegular (a : ℕ → ℝ) : Prop :=
  ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s | 1 / 2 < s.re} ∧
    ∀ s : ℂ, 1 < s.re → LSeries (fun m ↦ (a m : ℂ)) s = 1 / (s - 1) + G s

/-- The von Mangoldt weight removed by dyadic deletion. -/
noncomputable def dyadicDeletedPart (m : ℕ) : ℂ :=
  (vonMangoldt m - deleteDyadic vonMangoldt m : ℝ)

private abbrev dyadicBlock (k : ℕ) : Set ℕ :=
  Set.Ioo ((2 ^ k) ^ 2) ((2 ^ k + 1) ^ 2)

private theorem card_dyadicBlock (k : ℕ) : Fintype.card (dyadicBlock k) = 2 * 2 ^ k := by
  rw [Fintype.card_Ioo, Nat.card_Ioo]
  have h : ((2 : ℕ) ^ k + 1) ^ 2 = (2 ^ k) ^ 2 + 2 * 2 ^ k + 1 := by ring
  omega

private theorem rpow_four_pow (k : ℕ) (x : ℝ) :
    ((4 : ℝ) ^ k) ^ x = ((4 : ℝ) ^ x) ^ k := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]

private theorem norm_term_dyadicBlock (s : ℂ) (hs : 0 < s.re) {k m : ℕ}
    (hm : m ∈ dyadicBlock k) :
    ‖LSeries.term dyadicDeletedPart s m‖ ≤
      ((k : ℝ) + 1) * Real.log 4 * ((4 : ℝ) ^ (-s.re)) ^ k := by
  have hpow (j : ℕ) : ((2 : ℕ) ^ j) ^ 2 = 4 ^ j := by rw [pow_right_comm]; norm_num
  have hm0 : 0 < m := (by positivity : 0 < ((2 : ℕ) ^ k) ^ 2).trans hm.1
  have hlo : (4 : ℝ) ^ k ≤ m := by exact_mod_cast (hpow k).symm.le.trans hm.1.le
  have hup : (m : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
    have h : (2 : ℕ) ^ k + 1 ≤ 2 ^ (k + 1) := by
      rw [pow_succ]
      have : 0 < (2 : ℕ) ^ k := by positivity
      omega
    exact_mod_cast hm.2.le.trans ((Nat.pow_le_pow_left h 2).trans_eq (hpow (k + 1)))
  have hlog : Real.log (m : ℝ) ≤ ((k : ℝ) + 1) * Real.log 4 := by
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
      Real.log_le_log (by exact_mod_cast hm0) hup
  have hdecay : (m : ℝ) ^ (-s.re) ≤ ((4 : ℝ) ^ (-s.re)) ^ k := by
    rw [← rpow_four_pow]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hlo (neg_nonpos.mpr hs.le)
  rw [LSeries.norm_term_eq, ite_eq_right hm0.ne', dyadicDeletedPart,
    deleteDyadic_of_mem ⟨k, hm⟩, sub_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  exact mul_le_mul (vonMangoldt_le_log.trans hlog) hdecay (by positivity) (by positivity)

theorem LSeriesSummable_dyadicDeletedPart {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable dyadicDeletedPart s := by
  classical
  let f (m : ℕ) := ‖LSeries.term dyadicDeletedPart s m‖
  let B (k : ℕ) := ((k : ℝ) + 1) * Real.log 4 * ((4 : ℝ) ^ (-s.re)) ^ k
  let r := 2 * (4 : ℝ) ^ (-s.re)
  have hr : ‖r‖ < 1 := by
    have h : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [r]; positivity)]
    dsimp [r]
    rw [← h, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hmajorant : Summable (fun k ↦ ((2 * 2 ^ k : ℕ) : ℝ) * B k) := by
    have hgeom : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_norm_lt_one hr
    have hlin : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
    refine ((hlin.add hgeom).mul_left (2 * Real.log 4)).congr fun k ↦ ?_
    simp only [B, r, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    ring
  have hblocks : Summable (fun m : Σ k, dyadicBlock k ↦ f m.2) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun _ ↦ ⟨_, hasSum_fintype _⟩, ?_⟩
    refine hmajorant.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [tsum_fintype]
    exact (Finset.sum_le_sum fun m _ ↦
      norm_term_dyadicBlock s (by linarith) m.property).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, card_dyadicBlock, nsmul_eq_mul])
  let e (m : {m // InDyadicSquare m}) : Σ k, dyadicBlock k :=
    ⟨m.property.choose, ⟨m, m.property.choose_spec⟩⟩
  have he : Function.Injective e := fun m n h ↦
    Subtype.ext (congrArg (fun x : Σ k, dyadicBlock k ↦ x.2.val) h)
  have hsupport : Summable (fun m : {m // InDyadicSquare m} ↦ f m) :=
    hblocks.comp_injective he
  apply Summable.of_norm
  refine ((summable_subtype_iff_indicator (s := {m | InDyadicSquare m}) (f := f)).mp
    hsupport).congr fun m ↦ ?_
  by_cases hm : InDyadicSquare m
  · exact Set.indicator_of_mem hm f
  · rw [Set.indicator_of_notMem hm]
    simp [dyadicDeletedPart, deleteDyadic_of_not hm, LSeries.term]

theorem analyticOnNhd_LSeries_dyadicDeletedPart :
    AnalyticOnNhd ℂ (LSeries dyadicDeletedPart) {s | 1 / 2 < s.re} := by
  have h : LSeries.abscissaOfAbsConv dyadicDeletedPart ≤ ((1 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      LSeriesSummable_dyadicDeletedPart (by simpa using hy)
  exact (LSeries_analyticOnNhd dyadicDeletedPart).mono fun s hs ↦
    h.trans_lt (EReal.coe_lt_coe_iff.mpr hs)

private theorem coe_deleteDyadic_vonMangoldt :
    (fun m ↦ (deleteDyadic vonMangoldt m : ℂ)) =
      (fun m ↦ (vonMangoldt m : ℂ)) - dyadicDeletedPart := by
  funext m
  simp [dyadicDeletedPart]

theorem LSeries_deleteDyadic_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun m ↦ (deleteDyadic vonMangoldt m : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s - LSeries dyadicDeletedPart s := by
  rw [coe_deleteDyadic_vonMangoldt,
    LSeries_sub (LSeriesSummable_vonMangoldt hs) (LSeriesSummable_dyadicDeletedPart (by linarith))]
  exact congrArg (· - LSeries dyadicDeletedPart s) (LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs)

theorem halfPlaneRegular_deleteDyadic_iff :
    HalfPlaneRegular (deleteDyadic vonMangoldt) ↔ HalfPlaneRegular vonMangoldt := by
  constructor
  · rintro ⟨G, hG, hEq⟩
    refine ⟨fun s ↦ G s + LSeries dyadicDeletedPart s,
      hG.add analyticOnNhd_LSeries_dyadicDeletedPart, fun s hs ↦ ?_⟩
    have h := hEq s hs
    rw [LSeries_deleteDyadic_vonMangoldt hs] at h
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    linear_combination h
  · rintro ⟨G, hG, hEq⟩
    refine ⟨fun s ↦ G s - LSeries dyadicDeletedPart s,
      hG.sub analyticOnNhd_LSeries_dyadicDeletedPart, fun s hs ↦ ?_⟩
    have h := hEq s hs
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at h
    rw [LSeries_deleteDyadic_vonMangoldt hs]
    linear_combination h

private theorem regularZeta_eq_mul {s : ℂ} (hs : s ≠ 1) :
    regularZeta s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs ..

private theorem zeta_logDeriv_eq_regularZeta {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s =
      1 / (s - 1) + (-deriv regularZeta s / regularZeta s) := by
  have hshift : DifferentiableAt ℂ (fun z : ℂ ↦ z - 1) s := by fun_prop
  have h := (logDeriv_congr_nhds (regularZeta_near hs)).eq_of_nhds.trans
    (logDeriv_fun_mul s (sub_ne_zero.mpr hs) hz hshift (differentiableAt_riemannZeta hs))
  simp only [logDeriv_apply, deriv_sub_const, deriv_id''] at h
  simp only [neg_div]
  linear_combination h

theorem halfPlaneRegular_vonMangoldt_of_rh (rh : RiemannHypothesis) :
    HalfPlaneRegular vonMangoldt := by
  have hzero := zetaZeroFree_of_riemannHypothesis rh
  refine ⟨fun s ↦ -deriv regularZeta s / regularZeta s, ?_, fun s hs ↦ ?_⟩
  · intro s hs
    have hz : regularZeta s ≠ 0 := by
      rcases eq_or_ne s 1 with rfl | h
      · simp [regularZeta]
      · rw [regularZeta_eq_mul h]
        exact mul_ne_zero (sub_ne_zero.mpr h) (hzero s hs)
    exact ((analytic_regularZeta s).deriv.neg).div (analytic_regularZeta s) hz
  · rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    exact zeta_logDeriv_eq_regularZeta (by rintro rfl; norm_num at hs)
      (riemannZeta_ne_zero_of_one_lt_re hs)

/-- An analytic remainder for the von Mangoldt L-series forces zeta nonvanishing. -/
theorem zetaZeroFree_of_halfPlaneRegular_vonMangoldt (h : HalfPlaneRegular vonMangoldt) :
    ZetaZeroFree (1 / 2) := by
  obtain ⟨G, hG, hSeries⟩ := h
  let H := {z : ℂ | 1 / 2 < z.re}
  have hOpen : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hConn : IsPreconnected H :=
    ((convex_Ioi (𝕜 := ℝ) (1 / 2 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have hODE : AnalyticOnNhd ℂ (fun z ↦ deriv regularZeta z + G z * regularZeta z) H :=
    fun z hz ↦ (analytic_regularZeta z).deriv.add ((hG z hz).mul (analytic_regularZeta z))
  have hEq := hODE.eqOn_zero_of_preconnected_of_eventuallyEq_zero hConn
    (z₀ := (2 : ℂ)) (by norm_num [H]) (by
      have hRight : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [hRight] with z hz
      have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
      have hzeta := riemannZeta_ne_zero_of_one_lt_re hz
      have hGz := hSeries z hz
      rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz,
        zeta_logDeriv_eq_regularZeta hz1 hzeta] at hGz
      have hReg : regularZeta z ≠ 0 := by
        rw [regularZeta_eq_mul hz1]
        exact mul_ne_zero (sub_ne_zero.mpr hz1) hzeta
      have hMul := (eq_div_iff hReg).mp
        (add_left_cancel hGz.symm : G z = -deriv regularZeta z / regularZeta z)
      change deriv regularZeta z + G z * regularZeta z = 0
      linear_combination hMul)
  intro s hs hzeta
  have hs1 : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hzeta
  have hz : regularZeta s = 0 := by rw [regularZeta_eq_mul hs1, hzeta, mul_zero]
  have hnear : deriv regularZeta =ᶠ[𝓝 s] fun z ↦ (-G z) * regularZeta z := by
    filter_upwards [hOpen.mem_nhds hs] with z hz
    have h := hEq hz
    change deriv regularZeta z + G z * regularZeta z = 0 at h
    rw [neg_mul]
    linear_combination h
  have hu := analytic_regularZeta s
  have hfinite : analyticOrderAt regularZeta s ≠ ⊤ := by
    intro htop
    have ha : AnalyticOnNhd ℂ regularZeta Set.univ := fun z _ ↦ analytic_regularZeta z
    have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ s) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ (1 : ℂ))
    simp [regularZeta] at hzero
  have hadd : analyticOrderAt (deriv regularZeta) s + 1 = analyticOrderAt regularZeta s := by
    simpa only [hz, sub_zero] using hu.analyticOrderAt_deriv_add_one
  have hle : analyticOrderAt regularZeta s ≤ analyticOrderAt (deriv regularZeta) s := by
    have hNeg : AnalyticAt ℂ (fun z ↦ -G z) s := (hG s hs).neg
    rw [analyticOrderAt_congr hnear, analyticOrderAt_fun_mul hNeg hu]
    exact le_add_self
  have hd : analyticOrderAt (deriv regularZeta) s < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun ht ↦ hfinite ?_
    simpa [ht] using hadd.symm
  rw [← hadd, ← ENat.natCast_lift _ hd] at hle
  exact (not_le_of_gt ENat.natCast_lt_succ) hle

/-- Zero-freeness right of the critical line is equivalent to RH, by the functional equation. -/
theorem riemannHypothesis_of_zetaZeroFree_half (h : ZetaZeroFree (1 / 2)) :
    RiemannHypothesis := by
  intro s hz htrivial hs1
  refine le_antisymm (le_of_not_gt fun hs ↦ h s hs hz) (le_of_not_gt fun hs ↦ ?_)
  have hpos : 0 < s.re := lt_of_not_ge fun hnonpos ↦
    htrivial ((riemannZeta_eq_zero_iff_of_re_nonpos hnonpos).mp hz)
  have hneg : ∀ n : ℕ, s ≠ -n := by
    rintro n rfl
    exact (not_lt_of_ge (by simp : (-(n : ℂ)).re ≤ 0)) hpos
  apply h (1 - s) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  rw [riemannZeta_one_sub hneg hs1, hz, mul_zero]

theorem halfPlaneRegular_vonMangoldt_iff_rh : HalfPlaneRegular vonMangoldt ↔ RiemannHypothesis :=
  ⟨fun h ↦ riemannHypothesis_of_zetaZeroFree_half (zetaZeroFree_of_halfPlaneRegular_vonMangoldt h),
    halfPlaneRegular_vonMangoldt_of_rh⟩

/-- The deleted weight satisfies a property equivalent to RH, yet misses infinitely many
square intervals. -/
theorem halfPlaneRegular_deleteDyadic_iff_rh :
    HalfPlaneRegular (deleteDyadic vonMangoldt) ↔ RiemannHypothesis :=
  halfPlaneRegular_deleteDyadic_iff.trans halfPlaneRegular_vonMangoldt_iff_rh

/-- RH-strength analytic information is preserved by dyadic deletion. -/
theorem rh_barrier (rh : RiemannHypothesis) :
    let a := deleteDyadic vonMangoldt
    HalfPlaneRegular a ∧ 0 ≤ a ∧ a ≤ vonMangoldt ∧
      ∃ᶠ n : ℕ in Filter.atTop, primeMass a n = 0 :=
  ⟨halfPlaneRegular_deleteDyadic_iff.mpr (halfPlaneRegular_vonMangoldt_of_rh rh),
    deleteDyadic_nonneg (fun _ ↦ vonMangoldt_nonneg),
    deleteDyadic_le (fun _ ↦ vonMangoldt_nonneg),
    frequently_primeMass_deleteDyadic_eq_zero vonMangoldt⟩

end LegendreConjecture

/-- info: 'LegendreConjecture.LSeriesSummable_dyadicDeletedPart' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.LSeriesSummable_dyadicDeletedPart

/-- info: 'LegendreConjecture.analyticOnNhd_LSeries_dyadicDeletedPart' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.analyticOnNhd_LSeries_dyadicDeletedPart

/-- info: 'LegendreConjecture.LSeries_deleteDyadic_vonMangoldt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.LSeries_deleteDyadic_vonMangoldt

/-- info: 'LegendreConjecture.halfPlaneRegular_deleteDyadic_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.halfPlaneRegular_deleteDyadic_iff

/-- info: 'LegendreConjecture.halfPlaneRegular_vonMangoldt_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.halfPlaneRegular_vonMangoldt_of_rh

/-- info: 'LegendreConjecture.zetaZeroFree_of_halfPlaneRegular_vonMangoldt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.zetaZeroFree_of_halfPlaneRegular_vonMangoldt

/-- info: 'LegendreConjecture.rh_barrier' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.rh_barrier

/-- info: 'LegendreConjecture.riemannHypothesis_of_zetaZeroFree_half' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.riemannHypothesis_of_zetaZeroFree_half

/-- info: 'LegendreConjecture.halfPlaneRegular_vonMangoldt_iff_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.halfPlaneRegular_vonMangoldt_iff_rh

/-- info: 'LegendreConjecture.halfPlaneRegular_deleteDyadic_iff_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.halfPlaneRegular_deleteDyadic_iff_rh
