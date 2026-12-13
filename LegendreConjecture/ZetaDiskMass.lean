module

public import LegendreConjecture.ZetaPrincipalPart
public import Mathlib.NumberTheory.LSeries.ZetaZeros
import LegendreConjecture.JensenZeros

/-! A quadratic bound on the mass of zeta zeros in expanding disks. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Metric

theorem regular_order {p : ℂ} (hp : p ≠ 1) :
    analyticOrderNatAt regularZeta p = analyticOrderNatAt riemannZeta p := by
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) p := analyticAt_id.fun_sub analyticAt_const
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr (regularZeta_near hp),
    ← Pi.mul_def, analyticOrderAt_mul hf (analyticOn_riemannZeta p (by simpa using hp)),
    hf.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hp), zero_add]

theorem regular_two : regularZeta 2 ≠ 0 := by
  rw [(regularZeta_near (by norm_num : (2 : ℂ) ≠ 1)).eq_of_nhds]
  exact mul_ne_zero (by norm_num) (riemannZeta_ne_zero_of_one_lt_re (by norm_num))

theorem disk_mass {A : ℝ} (ha : 1 ≤ A)
    (hg : ∀ s : ℂ, s ≠ 1 → ‖(s - 1) * riemannZeta s‖ ≤ Real.exp (A * (1 + ‖s‖)^2)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℝ, 2 ≤ r → ∃ (S : Finset ℂ) (M : ℝ),
      (∀ p : ℂ, p ∈ S ↔ ‖p - 2‖ ≤ 16 * r ∧ riemannZeta p = 0) ∧
      (S.card : ℝ) ≤ K * r^2 ∧
      (∑ p ∈ S, (analyticOrderNatAt regularZeta p : ℝ)) ≤ K * r^2 ∧
      (∀ z ∈ Metric.sphere (2 : ℂ) (20 * r), ‖regularZeta z‖ ≤ Real.exp M) ∧
      M - Real.log ‖regularZeta 2‖ ≤ K * r^2 := by
  classical
  let L := Real.log ‖regularZeta 2‖
  let C := A * 23^2 + |L|
  let D := Real.log (20 / 16)
  let K := max 1 (max C (C / D))
  have hA : 0 ≤ A := zero_le_one.trans ha
  have hD : 0 < D := Real.log_pos (by norm_num)
  have hK : C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKD : C / D ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hfinite (p : ℂ) : analyticOrderAt regularZeta p ≠ ⊤ := by
    have hf : AnalyticOnNhd ℂ regularZeta Set.univ := fun z _ ↦ analytic_regularZeta z
    exact hf.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) (Set.mem_univ p)
      (by rw [(analytic_regularZeta 2).analyticOrderAt_eq_zero.mpr regular_two]; simp)
  refine ⟨K, le_max_left _ _, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have hrSq : 1 ≤ r^2 := by nlinarith
  let S := (isCompact_closedBall (2 : ℂ) (16 * r)).inter_riemannZetaZeros_finite.toFinset
  let M := A * (23 * r)^2
  have hS (p : ℂ) : p ∈ S ↔ ‖p - 2‖ ≤ 16 * r ∧ riemannZeta p = 0 := by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_closedBall, dist_eq_norm,
      mem_riemannZetaZeros]
  have hnotOne (p : ℂ) (hp : p ∈ S) : p ≠ 1 := by
    rintro rfl
    exact riemannZeta_one_ne_zero ((hS 1).mp hp).2
  have hExp : 1 ≤ Real.exp M := Real.one_le_exp_iff.mpr (mul_nonneg hA (sq_nonneg _))
  have hb (z : ℂ) (hz : z ∈ sphere (2 : ℂ) (20 * r)) : ‖regularZeta z‖ ≤ Real.exp M := by
    rcases eq_or_ne z 1 with rfl | hz1
    · simpa [regularZeta] using hExp
    have hdist : ‖z - 2‖ = 20 * r := by simpa only [mem_sphere, dist_eq_norm] using hz
    have hnorm : ‖z‖ ≤ 20 * r + 2 := by
      simpa only [hdist, Complex.norm_two] using norm_le_norm_sub_add z (2 : ℂ)
    have hsize : 1 + ‖z‖ ≤ 23 * r := by linarith
    rw [(regularZeta_near hz1).eq_of_nhds]
    exact (hg z hz1).trans (Real.exp_monotone
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize 2) hA))
  have hlog : M - L ≤ C * r^2 := calc
    M - L ≤ M + |L| * r^2 := by
      have h := (neg_le_abs L).trans (le_mul_of_one_le_right (abs_nonneg L) hrSq)
      linarith
    _ = C * r^2 := by dsimp [C, M]; ring
  have hfactor (p : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) p :=
    analyticAt_id.fun_sub analyticAt_const
  have hpositive (p : ℂ) (hp : p ∈ S) : 1 ≤ (analyticOrderNatAt regularZeta p : ℝ) := by
    have hzero : regularZeta p = 0 := by
      rw [(regularZeta_near (hnotOne p hp)).eq_of_nhds, ((hS p).mp hp).2, mul_zero]
    exact_mod_cast ENat.toNat_pos ((analytic_regularZeta p).analyticOrderAt_ne_zero.mpr hzero)
      (hfinite p)
  have hJ := jensen_zeta_count (f := regularZeta) (g := fun z ↦ z - 1)
    (c := 2) (r := 16 * r) (R := 20 * r) S (by positivity) (by linarith) hExp
    (fun z _ ↦ analytic_regularZeta z) regular_two hb
    (fun p hp ↦ by simpa only [mem_closedBall, dist_eq_norm] using ((hS p).mp hp).1)
    hnotOne (fun p _ ↦ hfactor p) (fun p hp ↦ regularZeta_near (hnotOne p hp))
  rw [Real.log_div (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr regular_two), Real.log_exp,
    mul_div_mul_right _ _ hr0.ne'] at hJ
  have hmass : (∑ p ∈ S, (analyticOrderNatAt regularZeta p : ℝ)) ≤ K * r^2 := calc
    (∑ p ∈ S, (analyticOrderNatAt regularZeta p : ℝ)) =
        ∑ p ∈ S, (analyticOrderNatAt riemannZeta p : ℝ) := by
      exact Finset.sum_congr rfl fun p hp ↦ by rw [regular_order (hnotOne p hp)]
    _ ≤ (M - L) / D := hJ
    _ ≤ (C / D) * r^2 := by
      rw [← mul_div_right_comm]
      exact div_le_div_of_nonneg_right hlog hD.le
    _ ≤ K * r^2 := mul_le_mul_of_nonneg_right hKD (sq_nonneg _)
  have hcard : (S.card : ℝ) ≤ ∑ p ∈ S, (analyticOrderNatAt regularZeta p : ℝ) := calc
    (S.card : ℝ) = ∑ _p ∈ S, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum hpositive
  exact ⟨S, M, hS, hcard.trans hmass, hmass, hb,
    hlog.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))⟩

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.regular_two' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.regular_two

/-- info: 'LegendreConjecture.OneSidedZeros.disk_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.disk_mass
