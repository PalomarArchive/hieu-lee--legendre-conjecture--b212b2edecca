module

public import LegendreConjecture.PrimeTransform
public import Mathlib.Analysis.Analytic.Order
import LegendreConjecture.CircleResidues
import LegendreConjecture.ZetaPrincipalPart
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expanding circles tangent to the line of absolute convergence.
Each fixed singularity eventually lies strictly inside. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Filter Metric
open scoped Topology Real

def zetaSingular (p : ℂ) : Prop := p = 1 ∨ riemannZeta p = 0

open scoped Classical in
def realResidue (W : ℂ → ℂ) (p : ℂ) : ℝ :=
  if p = 1 then (W p).re else if riemannZeta p = 0 then
    -(analyticOrderNatAt riemannZeta p : ℝ) * (W p).re else 0

def clearCircle (R : ℝ) : Prop :=
  0 < R ∧ ∀ p ∈ sphere (2 - (R : ℂ)) R, ¬ zetaSingular p

def circularValue (F : ℝ → ℝ) (R : ℝ) : ℂ :=
  (∮ z in C(2 - (R : ℂ), R), zetaIntegrand F z) / (2 * π * Complex.I)

theorem analytic_neg_zeta_logDeriv {p : ℂ} (h : ¬ zetaSingular p) :
    AnalyticAt ℂ (fun z ↦ -deriv riemannZeta z / riemannZeta z) p := by
  have ha := analyticOn_riemannZeta p (show p ≠ 1 from fun h1 ↦ h (.inl h1))
  exact ha.deriv.neg.fun_div ha (fun hz ↦ h (.inr hz))

theorem circularValue_eq_sum {F : ℝ → ℝ} (hc : Continuous F) (hs : HasCompactSupport F)
    {R : ℝ} (hr : clearCircle R) :
    (circularValue F R).re = ∑' p : ℂ,
      (closedBall (2 - (R : ℂ)) R).indicator (realResidue (logTransform F)) p := by
  classical
  let B := closedBall (2 - (R : ℂ)) R
  let S := (isCompact_closedBall (2 - (R : ℂ)) R).inter_riemannZetaZeros_finite.toFinset
  let T := (insert (1 : ℂ) S).filter (· ∈ B)
  have hmem (p : ℂ) : p ∈ T ↔ p ∈ B ∧ zetaSingular p := by
    simp only [T, S, Finset.mem_filter, Finset.mem_insert, Set.Finite.mem_toFinset,
      Set.mem_inter_iff, mem_riemannZetaZeros, zetaSingular]
    unfold B
    tauto
  have hint (p : ℂ) (hp : p ∈ T) : p ∈ ball (2 - (R : ℂ)) R := by
    obtain ⟨hm,hz⟩ := (hmem p).mp hp
    exact lt_of_le_of_ne (mem_closedBall.mp hm) (fun he ↦ hr.2 p (mem_sphere.mpr he) hz)
  let b (p : ℂ) := if p = 1 then (1 : ℂ) else -(analyticOrderNatAt riemannZeta p : ℂ)
  have he := circle_residues hr.1 T (fun z ↦ -deriv riemannZeta z / riemannZeta z)
    (logTransform F) b hint
    (fun z hz hnot ↦ analytic_neg_zeta_logDeriv fun h ↦ hnot ((hmem z).mpr ⟨hz,h⟩))
    (analytic_logTransform hc hs) (fun p _ ↦ zeta_principal_part p)
  have hn : (2 * π * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  unfold circularValue zetaIntegrand
  rw [he, mul_div_cancel_left₀ _ hn, Complex.re_sum, tsum_eq_sum (s := T)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hm,hz⟩ := (hmem p).mp hp
    rw [Set.indicator_of_mem hm]
    rcases hz with rfl | hz
    · simp [b, realResidue]
    · by_cases hp1 : p = 1 <;> simp [b, realResidue, hp1, hz]
  · intro p hp
    by_cases hm : p ∈ B
    · have hnz : ¬ zetaSingular p := fun h ↦ hp ((hmem p).mpr ⟨hm,h⟩)
      rw [Set.indicator_of_mem hm]
      simp [realResidue, show p ≠ 1 from fun h ↦ hnz (.inl h),
        show riemannZeta p ≠ 0 from fun h ↦ hnz (.inr h)]
    exact Set.indicator_of_notMem hm _

private theorem eventually_inside {p : ℂ} (hp : zetaSingular p) :
    ∀ᶠ R : ℝ in atTop, p ∈ closedBall (2 - (R : ℂ)) R := by
  have h : p.re < 2 := by
    rcases hp with rfl | hz
    · norm_num
    exact lt_trans (lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz) (by norm_num)
  let x := 2 - p.re
  have hx : 0 < x := sub_pos.mpr h
  filter_upwards [eventually_ge_atTop ((x^2 + p.im^2) / (2*x)),
    eventually_ge_atTop (0 : ℝ)] with R hr hr0
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr0,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hb := (div_le_iff₀ (by positivity : 0 < 2*x)).mp hr
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  unfold x at hb
  linarith only [hb]

/-- The residue side converges along any sequence of clear tangent circles. -/
theorem circularValue_limit {F : ℝ → ℝ} (hc : Continuous F) (hs : HasCompactSupport F)
    {L : ℝ} (hsum : HasSum (realResidue (logTransform F)) L)
    {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) (hclear : ∀ᶠ j in atTop, clearCircle (R j)) :
    Tendsto (fun j ↦ (circularValue F (R j)).re) atTop (𝓝 L) := by
  classical
  let g := realResidue (logTransform F)
  let f (j : ℕ) := (closedBall (2 - (R j : ℂ)) (R j)).indicator g
  have hlim (p : ℂ) : Tendsto (fun j ↦ f j p) atTop (𝓝 (g p)) := by
    apply tendsto_const_nhds.congr'
    by_cases hp : zetaSingular p
    · filter_upwards [hr.eventually (eventually_inside hp)] with j hj
      exact (Set.indicator_of_mem hj g).symm
    have hg : g p = 0 := by
      simp [g, realResidue, show p ≠ 1 from fun h ↦ hp (.inl h),
        show riemannZeta p ≠ 0 from fun h ↦ hp (.inr h)]
    exact Eventually.of_forall fun j ↦ by simp [f, Set.indicator, hg]
  have hb : ∀ᶠ j in atTop, ∀ p : ℂ, ‖f j p‖ ≤ ‖g p‖ := by
    refine Eventually.of_forall fun j p ↦ ?_
    unfold f Set.indicator
    split <;> simp
  have ht := tendsto_tsum_of_dominated_convergence hsum.summable.norm hlim hb
  rw [hsum.tsum_eq] at ht
  exact ht.congr' (hclear.mono fun j hj ↦ (circularValue_eq_sum hc hs hj).symm)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.circularValue_limit' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.circularValue_limit
