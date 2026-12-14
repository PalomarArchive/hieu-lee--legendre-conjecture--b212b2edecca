module

public import LegendreConjecture.ZetaTrapHadamard
import all LegendreConjecture.GammaGrowth
import LegendreConjecture.ZetaAbsolute
import LegendreConjecture.ZetaCircleBound
import LegendreConjecture.ZetaStripGrowth
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subquadratic logarithmic growth of the entire Riemann xi function. -/

public section

namespace ZetaPrimeTrap

open Complex Filter Set LegendreConjecture.OneSidedZeros
open scoped Asymptotics Topology

private theorem regularizedZeta_eq {z : ℂ} (hz : z ≠ 1) :
    riemannZeta₁ z = (z - 1) * riemannZeta z := by
  rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]

private theorem regularizedZeta_polynomial : ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℂ, 1 / 2 ≤ z.re →
    ‖riemannZeta₁ z‖ ≤ K * (1 + ‖z‖) ^ 3 := by
  obtain ⟨A, hA, habs⟩ := zeta_absolute
  obtain ⟨B, hB, hstrip⟩ := zeta_strip_growth
  obtain ⟨C, hC, hgrowth⟩ := regular_zeta_growth
  let K := max A B
  have hK : 1 ≤ K := hA.trans (le_max_left _ _)
  have hbound (z : ℂ) (hz : z.re = 1 / 2 ∨ 5 / 4 ≤ z.re) :
      ‖riemannZeta₁ z‖ ≤ K * (1 + ‖z‖) ^ 3 := by
    have hne : z ≠ 1 := by
      rintro rfl
      norm_num at hz
    have hp : ‖z - 1‖ ≤ 1 + ‖z‖ := by simpa [add_comm] using norm_sub_le z 1
    have hzeta : ‖riemannZeta z‖ ≤ K * (1 + ‖z‖) ^ 2 := by
      rcases hz with h | h
      · exact (hstrip z (by linarith) h.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      · have hsq : 1 ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
        exact ((habs z h).1.trans (le_max_left _ _)).trans
          (le_mul_of_one_le_right (by linarith) hsq)
    calc
      ‖riemannZeta₁ z‖ = ‖z - 1‖ * ‖riemannZeta z‖ := by rw [regularizedZeta_eq hne, norm_mul]
      _ ≤ (1 + ‖z‖) * (K * (1 + ‖z‖) ^ 2) := by gcongr
      _ = K * (1 + ‖z‖) ^ 3 := by ring
  let f (z : ℂ) := riemannZeta₁ z / (z + 1) ^ 3
  have hden (z : ℂ) (hz : 1 / 2 ≤ z.re) : 1 ≤ ‖z + 1‖ := by
    have h := Complex.re_le_norm (z + 1)
    simp only [add_re, one_re] at h
    linarith
  have hfd : DiffContOnCl ℂ f (re ⁻¹' Ioo (1 / 2) (5 / 4)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hclosure : closure (re ⁻¹' Ioo (1 / 2) (5 / 4)) ⊆ re ⁻¹' Ici (1 / 2) :=
      closure_minimal (fun _ hw ↦ hw.1.le) (isClosed_Ici.preimage Complex.continuous_re)
    have hp : (z + 1) ^ 3 ≠ 0 :=
      pow_ne_zero _ (norm_pos_iff.mp (by linarith [hden z (hclosure hz)]))
    exact ((differentiable_riemannZeta₁ z).div (by fun_prop) hp).differentiableWithinAt
  have hedges (z : ℂ) (hz : z.re = 1 / 2 ∨ 5 / 4 ≤ z.re) : ‖f z‖ ≤ 27 * K := by
    have hd := hden z (by rcases hz with h | h <;> linarith)
    have htri : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_sub_le (z + 1) (1 : ℂ)
    have hratio : 1 + ‖z‖ ≤ 3 * ‖z + 1‖ := by linarith
    change ‖riemannZeta₁ z / (z + 1) ^ 3‖ ≤ _
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hd) _)]
    calc
      ‖riemannZeta₁ z‖ ≤ K * (1 + ‖z‖) ^ 3 := hbound z hz
      _ ≤ K * (3 * ‖z + 1‖) ^ 3 := by gcongr
      _ = 27 * K * ‖z + 1‖ ^ 3 := by ring
  have hcoarse : ∃ c < Real.pi / ((5 / 4 : ℝ) - 1 / 2), ∃ D : ℝ,
      f =O[comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (1 / 2) (5 / 4))]
        fun z ↦ Real.exp (D * Real.exp (c * |z.im|)) := by
    have hc : 1 < Real.pi / ((5 / 4 : ℝ) - 1 / 2) :=
      (lt_div_iff₀ (by norm_num)).2
        ((show (1 : ℝ) * (5 / 4 - 1 / 2) < 3 by norm_num).trans Real.pi_gt_three)
    refine ⟨1, hc, 18 * C, Asymptotics.IsBigO.of_bound' ?_⟩
    apply eventually_inf_principal.mpr
    apply Eventually.of_forall
    intro z hz
    have hlo : 1 / 2 < z.re := hz.1
    have hhi : z.re < 5 / 4 := hz.2
    have hnorm : 1 + ‖z‖ ≤ 3 + |z.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos (by linarith : 0 < z.re)] at h
      linarith
    have hquad : (1 + ‖z‖) ^ 2 ≤ 18 * Real.exp |z.im| := by
      refine (pow_le_pow_left₀ (by positivity) hnorm 2).trans ?_
      nlinarith [Real.quadratic_le_exp_of_nonneg (abs_nonneg z.im), abs_nonneg z.im]
    have hzeta : ‖riemannZeta₁ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ 2) := by
      by_cases heq : z = 1
      · rw [heq, riemannZeta₁_one, norm_one]
        exact Real.one_le_exp (mul_nonneg (by linarith) (sq_nonneg _))
      · rw [regularizedZeta_eq heq]
        exact hgrowth z heq
    calc
      ‖f z‖ ≤ ‖riemannZeta₁ z‖ := by
        change ‖riemannZeta₁ z / (z + 1) ^ 3‖ ≤ _
        rw [norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) (one_le_pow₀ (hden z hlo.le))
      _ ≤ Real.exp (C * (1 + ‖z‖) ^ 2) := hzeta
      _ ≤ ‖Real.exp (18 * C * Real.exp (1 * |z.im|))‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), one_mul, Real.exp_le_exp,
          mul_comm 18 C, mul_assoc]
        exact mul_le_mul_of_nonneg_left hquad (by linarith)
  refine ⟨27 * K, by linarith, fun z hz ↦ ?_⟩
  by_cases hh : 5 / 4 ≤ z.re
  · exact (hbound z (.inr hh)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hf := PhragmenLindelof.vertical_strip hfd hcoarse
    (fun w hw ↦ hedges w (.inl hw)) (fun w hw ↦ hedges w (.inr hw.ge)) hz (le_of_not_ge hh)
  change ‖riemannZeta₁ z / (z + 1) ^ 3‖ ≤ 27 * K at hf
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (zero_lt_one.trans_le (hden z hz)) _)] at hf
  have htri : ‖z + 1‖ ≤ 1 + ‖z‖ := by simpa [add_comm] using norm_add_le z 1
  exact hf.trans (by gcongr)

private theorem gamma_bound {z : ℂ} (hz : 1 / 4 ≤ z.re) {T : ℝ} (hT : 1 + ‖z‖ ≤ T) :
    ‖Gamma z‖ ≤ max 1 (Real.Gamma (1 / 4)) * Real.exp (T * Real.log T) := by
  let n := ⌈z.re⌉₊
  have hpos : 0 < z.re := by linarith
  have ht : 1 ≤ T := by linarith [norm_nonneg z]
  have hn : (n : ℝ) ≤ T := by
    have hceil : (n : ℝ) < z.re + 1 := Nat.ceil_lt_add_one hpos.le
    linarith [Complex.re_le_norm z]
  have hright : z.re ≤ (n : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
  have hGamma := Real.convexOn_Gamma.le_on_segment
    (show (1 / 4 : ℝ) ∈ Ioi 0 from by norm_num)
    (mem_Ioi.mpr (by positivity : 0 < (n : ℝ) + 1))
    (show z.re ∈ segment ℝ (1 / 4) ((n : ℝ) + 1) by
      rw [segment_eq_Icc (hz.trans hright)]
      exact ⟨hz, hright⟩)
  have he : 1 ≤ Real.exp (T * Real.log T) := Real.one_le_exp
    (mul_nonneg (by linarith) (Real.log_nonneg ht))
  refine (norm_gamma_le_gamma_re z hpos).trans (hGamma.trans (max_le ?_ ?_))
  · exact (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) he)
  · rw [Real.Gamma_nat_eq_factorial]
    calc
      (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ T ^ n := pow_le_pow_left₀ (Nat.cast_nonneg n) hn _
      _ = Real.exp ((n : ℝ) * Real.log T) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ ≤ Real.exp (T * Real.log T) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hn (Real.log_nonneg ht))
      _ ≤ max 1 (Real.Gamma (1 / 4)) * Real.exp (T * Real.log T) := by
        exact le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_left _ _)

/-- On circles of radius `8*r`, the logarithmic growth of `ξ` is `o(r²)`. -/
theorem xi_subquadratic : ∃ M : ℝ → ℝ,
    (∀ r : ℝ, 1 ≤ r → 0 < M r ∧ ∀ z : ℂ, ‖z‖ = 8 * r → ‖xi z‖ ≤ Real.exp (M r)) ∧
    Tendsto (fun r ↦ M r / r ^ 2) atTop (𝓝 0) := by
  obtain ⟨K, hK, hζ⟩ := regularizedZeta_polynomial
  let A := max 1 (Real.Gamma (1 / 4))
  have hA : 1 ≤ A := le_max_left _ _
  let M (r : ℝ) := K * A + (10 * r + 4) * Real.log (10 * r)
  refine ⟨M, ?_, ?_⟩
  · intro r hr
    let T := 10 * r
    have hT : 1 < T := by dsimp [T]; linarith
    have hlog := Real.log_pos hT
    have hK_pos : 0 < K := by linarith
    have hA_pos : 0 < A := by linarith
    refine ⟨by change 0 < K * A + (T + 4) * Real.log T; positivity, fun z hz ↦ ?_⟩
    have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; linarith
    have hz1 : z ≠ 1 := by rintro rfl; rw [norm_one] at hz; linarith
    have hright (w : ℂ) (hw : 1 / 2 ≤ w.re) (hw1 : w ≠ 1) (hwn : ‖w‖ ≤ 8 * r + 1) :
        ‖xi w‖ ≤ Real.exp (M r) := by
      have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
      have hhalf : (1 / 4 : ℝ) ≤ (w / 2).re := by rw [div_ofNat_re]; linarith
      have hhalfT : 1 + ‖w / 2‖ ≤ T := by
        rw [norm_div, Complex.norm_two]
        dsimp [T]
        linarith
      have hfullT : 1 + ‖w‖ ≤ T := by dsimp [T]; linarith
      have hp : ‖(Real.pi : ℂ) ^ (-w / 2)‖ ≤ 1 := by
        rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos, div_ofNat_re, neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
      have hcomp : completedRiemannZeta w = riemannZeta w * Gammaℝ w := by
        rw [riemannZeta_def_of_ne_zero hw0,
          div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))]
      have hg : ‖Gammaℝ w‖ ≤ A * Real.exp (T * Real.log T) := by
        rw [Gammaℝ, norm_mul]
        calc
          _ ≤ 1 * ‖Gamma (w / 2)‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact gamma_bound hhalf hhalfT
      calc
        ‖xi w‖ = ‖w‖ * ‖riemannZeta₁ w‖ * ‖Gammaℝ w‖ / 2 := by
          rw [xi_eq_completed hw0 hw1, hcomp, regularizedZeta_eq hw1]
          simp only [norm_div, norm_mul, Complex.norm_two]
          ring
        _ ≤ ‖w‖ * ‖riemannZeta₁ w‖ * ‖Gammaℝ w‖ := div_le_self (by positivity) (by norm_num)
        _ ≤ T * (K * T ^ 3) * (A * Real.exp (T * Real.log T)) := by
          gcongr
          · linarith
          · exact (hζ w hw).trans (by gcongr)
        _ = (K * A) * (T ^ 4 * Real.exp (T * Real.log T)) := by ring
        _ ≤ Real.exp (M r) := by
          rw [show T ^ 4 = Real.exp ((4 : ℝ) * Real.log T) by
            simpa only [Nat.cast_ofNat, Real.exp_log (zero_lt_one.trans hT)] using
              (Real.exp_nat_mul (Real.log T) 4).symm]
          have hKA : K * A ≤ Real.exp (K * A) := by linarith [Real.add_one_le_exp (K * A)]
          calc
            _ ≤ Real.exp (K * A) * (Real.exp (4 * Real.log T) * Real.exp (T * Real.log T)) :=
              mul_le_mul_of_nonneg_right hKA (by positivity)
            _ = Real.exp (M r) := by
              simp only [← Real.exp_add]
              congr 1
              dsimp [M, T]
              ring
    by_cases hre : 1 / 2 ≤ z.re
    · exact hright z hre hz1 (by linarith)
    · rw [← xi_one_sub z]
      apply hright (1 - z) (by simp only [sub_re, one_re]; linarith) ?_ ?_
      · simpa using hz0
      · simpa [hz, add_comm] using norm_sub_le (1 : ℂ) z
  · have hlin : Tendsto (fun r : ℝ ↦ 10 * r) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have hlog : Tendsto (fun r : ℝ ↦ Real.log (10 * r) / (10 * r)) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa only [pow_one, one_mul, add_zero] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact h.comp hlin
    have hconst : Tendsto (fun r : ℝ ↦ K * A / r ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    have hcoeff : Tendsto (fun r : ℝ ↦ 100 + 40 / r) atTop (𝓝 (100 : ℝ)) := by
      have hdiv : Tendsto (fun r : ℝ ↦ 40 / r) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa only [add_zero] using (tendsto_const_nhds (x := (100 : ℝ))).add hdiv
    have hm := hconst.add (hcoeff.mul hlog)
    rw [mul_zero, add_zero] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp [M]
    field_simp [hr.ne']
    ring

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.xi_subquadratic' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.xi_subquadratic
