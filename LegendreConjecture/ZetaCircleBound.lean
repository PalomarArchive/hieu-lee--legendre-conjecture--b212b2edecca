module

public import LegendreConjecture.ZetaCircles
import LegendreConjecture.ZetaAbsolute
import LegendreConjecture.ZetaGrowthTransfer
import LegendreConjecture.ZetaStripGrowth
import LegendreConjecture.GammaGrowth
import LegendreConjecture.ZetaDiskMass
import LegendreConjecture.RemoveZeros
import LegendreConjecture.FactoredGrowth
import LegendreConjecture.FactoredLogDerivative
import LegendreConjecture.DiskLogDerivative
import LegendreConjecture.TangentAvoidance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial control of the logarithmic derivative on a sequence of circles
tangent at 2. Removing the zeros on a larger disk allows a Cauchy estimate
on the remaining factor, uniformly even on the far side of each circle. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Metric Real

theorem regular_zeta_growth :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, s ≠ 1 →
      ‖(s - 1) * riemannZeta s‖ ≤ exp (C * (1 + ‖s‖) ^ 2) := by
  obtain ⟨K,hK,h⟩ := zeta_absolute
  obtain ⟨L,hL,hl⟩ := zeta_strip_growth
  obtain ⟨A,hA,ha⟩ := gamma_growth
  apply zeta_growth_transfer (hK.trans (le_max_left K L)) hA _ _ ha
  · exact fun s h1 h2 ↦ (hl s h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · exact fun s hs ↦ (h s hs).1.trans (le_max_left _ _)

private theorem logDeriv_transfer {z : ℂ} (hz : ¬ zetaSingular z) {D : ℝ}
    (hd : 0 < D) (hs : 1 / D ≤ ‖z - 1‖) :
    ‖-deriv riemannZeta z / riemannZeta z‖ ≤ ‖logDeriv regularZeta z‖ + D := by
  have h1 : z ≠ 1 := fun h ↦ hz (.inl h)
  have hz0 : riemannZeta z ≠ 0 := fun h ↦ hz (.inr h)
  have he : logDeriv regularZeta z = 1 / (z-1) + logDeriv riemannZeta z := by
    rw [(logDeriv_congr_nhds (regularZeta_near h1)).eq_of_nhds,
      logDeriv_fun_mul (f := fun w : ℂ ↦ w - 1) z (sub_ne_zero.mpr h1) hz0 (by fun_prop)
        (differentiableAt_riemannZeta h1)]
    simp [logDeriv_apply]
  rw [neg_div, norm_neg, ← logDeriv_apply,
    show logDeriv riemannZeta z = logDeriv regularZeta z - 1 / (z-1) by rw [he]; ring]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h1)), mul_comm]
  exact (div_le_iff₀ hd).mp hs

private theorem regular_disk_estimate {r K M : ℝ} (hr : 2 ≤ r) (hk : 1 ≤ K)
    (S : Finset ℂ) (hS : ∀ p, p ∈ S ↔ ‖p - 2‖ ≤ 16 * r ∧ riemannZeta p = 0)
    (hm : (∑ p ∈ S, (analyticOrderNatAt regularZeta p : ℝ)) ≤ K * r ^ 2)
    (hb : ∀ z ∈ sphere (2 : ℂ) (20 * r), ‖regularZeta z‖ ≤ exp M)
    (hM : M - log ‖regularZeta 2‖ ≤ K * r ^ 2)
    {z : ℂ} (hz : ‖z - 2‖ ≤ 4 * r) {D : ℝ} (hd : 0 < D)
    (hsep : ∀ p ∈ S, 1 / D ≤ ‖z - p‖) :
    ‖logDeriv regularZeta z‖ ≤ 4 * (17 * K * r ^ 3) + D * (K * r ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < K := by linarith
  obtain ⟨g,ha,hn,he⟩ := remove_zeros regularZeta analytic_regularZeta regular_two S
  have hnz (w : ℂ) (hw : w ∈ ball (2 : ℂ) (4*(4*r))) : g w ≠ 0 := by
    intro h0
    have hf : regularZeta w = 0 := by rw [he, h0, mul_zero]
    have hw1 : w ≠ 1 := by rintro rfl; simp [regularZeta] at hf
    rw [(regularZeta_near hw1).eq_of_nhds] at hf
    rw [mem_ball, dist_eq_norm] at hw
    exact hn w ((hS w).mpr ⟨by linarith, (mul_eq_zero.mp hf).resolve_left
      (sub_ne_zero.mpr hw1)⟩) h0
  have hr4 : 1 ≤ 4*r := by linarith
  have hmax (w : ℂ) (hw : w ∈ ball (2 : ℂ) (4*(4*r))) :
      log ‖g w‖ - log ‖g 2‖ ≤ 17 * K*r^3 := by
    have hsr (p) (hp : p ∈ S) : ‖p-2‖ ≤ 4*(4*r) := by linarith [(hS p).mp hp |>.1]
    rw [show 20*r = 5*(4*r) by ring] at hb
    refine (factored_growth _ _ _ _ he ha hr4 hsr regular_two hb hw (hnz w hw)).trans ?_
    refine (add_le_add hM (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*(4*r)))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ r)
      (by positivity : 0 ≤ K*r^2)]
  have hg := disk_log_derivative hr4 (by positivity : 0 < 17*K*r^3)
    (fun w _ ↦ ha w) hnz hmax hz
  have hzin : z ∈ ball (2 : ℂ) (4*(4*r)) := by rw [mem_ball, dist_eq_norm]; linarith
  exact (factored_log_derivative _ _ _ _ he (ha z) (hnz z hzin) hd hsep).trans
    (add_le_add hg (mul_le_mul_of_nonneg_left hm hd.le))

private theorem sphere_scale {r R : ℝ} (hr : 2 ≤ r) (hR : R ∈ Set.Icc r (2 * r))
    {z : ℂ} (hz : z ∈ sphere (2 - (R : ℂ)) R) :
    ‖z-2‖ ≤ 4*r ∧ (z.re < 5/4 → r ≤ (1 + ‖z-2‖)^2) := by
  rw [mem_sphere, dist_eq_norm] at hz
  constructor
  · have h := norm_sub_le (z - (2 - (R : ℂ))) (R : ℂ)
    rw [hz, Complex.norm_real, norm_of_nonneg (by linarith [hR.1] : 0 ≤ R),
      show z - (2 - (R : ℂ)) - R = z - 2 by ring] at h
    linarith [hR.2]
  intro h
  have he := congrArg (fun v : ℝ ↦ v^2) hz
  have hsq : r ≤ ‖z-2‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im] at he ⊢
    nlinarith [hR.1, mul_le_mul_of_nonneg_right h.le (by linarith [hR.1] : 0 ≤ R)]
  nlinarith [norm_nonneg (z-2)]

/-- A polynomial bound in distance from the tangency point, uniform in the circle.
On the near arc we use absolute convergence directly. -/
theorem good_circles :
    ∃ (D : ℝ) (R : ℕ → ℝ), 0 < D ∧ Tendsto R atTop atTop ∧
      (∀ j, clearCircle (R j)) ∧ ∀ j, ∀ z ∈ sphere (2 - (R j : ℂ)) (R j),
        ‖-deriv riemannZeta z / riemannZeta z‖ ≤ D * (1 + ‖z - 2‖) ^ 8 := by
  classical
  obtain ⟨C,hC,hg⟩ := regular_zeta_growth
  obtain ⟨K,hK,hk⟩ := disk_mass hC hg
  obtain ⟨L,hL,hl⟩ := zeta_absolute
  let P := 100 * (K+2)
  let D := 68*K + P*K + P + L
  have hk0 : 0 < K := by linarith
  have hl0 : 0 < L := by linarith
  have hp : 0 < P := by unfold P; positivity
  have hd : 0 < D := by unfold D; positivity
  have hex (r : ℝ) (hr : 2 ≤ r) :
      ∃ R : ℝ, r ≤ R ∧ clearCircle R ∧ ∀ z ∈ sphere (2 - (R : ℂ)) R,
        ‖-deriv riemannZeta z / riemannZeta z‖ ≤ D * (1 + ‖z - 2‖) ^ 8 := by
    obtain ⟨S,M,hS,hcard,hm,hb,hM⟩ := hk r hr
    let T := insert (1 : ℂ) S
    have hre (p : ℂ) (hpT : p ∈ T) : p.re ≤ 1 := by
      rcases Finset.mem_insert.mp hpT with rfl | h
      · simp
      exact le_of_not_gt fun hlt ↦ riemannZeta_ne_zero_of_one_le_re hlt.le ((hS p).mp h).2
    obtain ⟨R,hR,havoid⟩ := tangent_avoidance T hre hr
    have hr0 : 0 < r := by linarith
    have hR0 := hr0.trans_le hR.1
    have hsize : (T.card : ℝ) ≤ (S.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le (1 : ℂ) S
    have hsep (z) (hz : z ∈ sphere (2 - (R : ℂ)) R) (p) (hpT : p ∈ T) :
        1 / (P*r^2) ≤ ‖z-p‖ := by
      apply le_trans _ (havoid z hz p hpT)
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      unfold P
      nlinarith only [hsize,hcard,show 1 ≤ r^2 by nlinarith]
    have hclear : clearCircle R := by
      refine ⟨hR0, fun z hz h ↦ ?_⟩
      have hmem : z ∈ T := by
        rcases h with h | h
        · exact Finset.mem_insert.mpr (.inl h)
        · have hbound := (sphere_scale hr hR hz).1
          exact Finset.mem_insert.mpr (.inr ((hS z).mpr ⟨by linarith,h⟩))
      have hpos := (show 0 < 1 / (P*r^2) by positivity).trans_le (hsep z hz z hmem)
      simp at hpos
    refine ⟨R,hR.1,hclear,?_⟩
    intro z hz
    have h1 : 1 ≤ 1 + ‖z-2‖ := le_add_of_nonneg_right (norm_nonneg _)
    by_cases h : 5/4 ≤ z.re
    · exact (hl z h).2.trans ((show L ≤ D by unfold D; linarith [mul_pos hp hk0]).trans
        (le_mul_of_one_le_right hd.le (one_le_pow₀ h1)))
    obtain ⟨hzn,hscale⟩ := sphere_scale hr hR hz
    have hdp : 0 < P*r^2 := by positivity
    have hreg := regular_disk_estimate hr hK S hS hm hb hM hzn hdp
      (fun p hmem ↦ hsep z hz p (Finset.mem_insert_of_mem hmem))
    refine (logDeriv_transfer (hclear.2 z hz) hdp (hsep z hz 1
      (Finset.mem_insert_self _ _))).trans ?_
    calc
      _ ≤ 4 * (17*K*r^3) + P*r^2*(K*r^2) + P*r^2 := add_le_add hreg le_rfl
      _ ≤ D * r^4 := by
        unfold D
        have hr1 : 1 ≤ r := by linarith
        linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by decide : 3 ≤ 4)) hk0.le,
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by decide : 2 ≤ 4)) hp.le,
          show 0 ≤ L*r^4 by positivity]
      _ ≤ _ := by
        rw [show (8 : ℕ) = 2*4 by decide, pow_mul]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr0.le (hscale (lt_of_not_ge h)) 4) hd.le
  choose R hR hclear hb using fun j : ℕ ↦ hex (j+2) (by simp)
  refine ⟨D,R,hd,?_,hclear,hb⟩
  exact tendsto_atTop_mono (fun j ↦ le_trans (by linarith : (j : ℝ) ≤ j+2) (hR j))
    tendsto_natCast_atTop_atTop

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.good_circles' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.good_circles
