module

public import LegendreConjecture.ZetaPrimeTrap
public import LegendreConjecture.ZetaTrapHadamard
public import LegendreConjecture.ZetaZeroWindow
import LegendreConjecture.ZetaHalfPlane
import LegendreConjecture.ZetaPrincipalPart
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Boundary signs and endpoint multiplicities for the deterministic ζ′ gap trap. -/

@[expose] public section

namespace ZetaPrimeTrap

open Complex Filter Set
open scoped Topology
open LegendreConjecture.OneSidedZeros

noncomputable def atHeight (x t : ℝ) : ℂ := (1 / 2 + x : ℝ) + (t : ℂ) * I

noncomputable def gapScale (a : ℝ) : ℝ := Real.log (a / (2 * Real.pi))

noncomputable def normalizedGap (a b : ℝ) : ℝ := (b - a) * gapScale a / (2 * Real.pi)

/-- Two distinct consecutive critical-line zero ordinates; endpoint zeros can be multiple. -/
def ConsecutiveCriticalZeros (a b : ℝ) : Prop :=
  0 < a ∧ a < b ∧ riemannZeta (atHeight 0 a) = 0 ∧ riemannZeta (atHeight 0 b) = 0 ∧
    ∀ t ∈ Ioo a b, riemannZeta (atHeight 0 t) ≠ 0

noncomputable def archimedeanTerm (s : ℂ) : ℝ :=
  (s⁻¹ + (s - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2).re

/-- A uniform real-part form of the digamma asymptotic, with explicit strip and height. -/
def DigammaVerticalEstimate : Prop :=
  ∃ A ≥ (0 : ℝ), ∃ t₀ : ℝ, ∀ σ ∈ Icc (1 / 2 : ℝ) 1, ∀ t ≥ t₀,
    |(digamma (((σ : ℂ) + (t : ℂ) * I) / 2)).re - Real.log (t / 2)| ≤ A / t

@[simp] theorem atHeight_re (x t : ℝ) : (atHeight x t).re = 1 / 2 + x := by
  simp [atHeight]

@[simp] theorem atHeight_im (x t : ℝ) : (atHeight x t).im = t := by
  simp [atHeight]

private theorem ne_one_atHeight {x t : ℝ} (ht : 0 < t) : atHeight x t ≠ 1 := by
  intro h
  have hh := congrArg Complex.im h
  simp only [atHeight_im, one_im] at hh
  exact ht.ne' hh

private theorem zeroIndex {t : ℝ} (ht : 0 < t) (hz : riemannZeta (atHeight 0 t) = 0) :
    ∃ ρ : NontrivialZero, ρ.1 = atHeight 0 t := by
  refine ⟨⟨atHeight 0 t, hz, ?_, ne_one_atHeight ht⟩, rfl⟩
  rintro ⟨n, hn⟩
  have hh := congrArg Complex.im hn
  have hz' : ((-2 : ℂ) * ((n : ℂ) + 1)).im = 0 := by simp [Complex.mul_im]
  rw [atHeight_im, hz'] at hh
  exact ht.ne' hh

/-- The exact loss of one in multiplicity at a repeated positive zeta zero. -/
theorem derivative_order_at_zeta_zero {z : ℂ} (hz : riemannZeta z = 0) (ht : 0 < z.im) :
    analyticOrderAt (deriv riemannZeta) z = (analyticOrderNatAt riemannZeta z - 1 : ℕ) := by
  have h1 : z ≠ 1 := by rintro rfl; simp at ht
  have ha := analyticOn_riemannZeta z (by simpa using h1)
  have hpos := analyticOrderNatAt_riemannZeta_pos hz ht
  have hfin : analyticOrderAt riemannZeta z ≠ ⊤ := by
    intro htop
    simp [analyticOrderNatAt, htop] at hpos
  have ho := Nat.cast_analyticOrderNatAt hfin
  have hm : (analyticOrderNatAt riemannZeta z - 1) + 1 =
      analyticOrderNatAt riemannZeta z := Nat.sub_add_cancel hpos
  apply analyticOrderAt_deriv_of_pos ha
  exact ho.symm.trans (by exact_mod_cast hm.symm)

/-- After clearing its pole at a positive zero, ζ′/ζ extends analytically with value
equal to the multiplicity of that zero. -/
theorem zeta_logDeriv_cleared_pole {p : ℂ} (ht : 0 < p.im) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = (analyticOrderNatAt riemannZeta p : ℂ) ∧
      (fun z ↦ (z - p) * logDeriv riemannZeta z) =ᶠ[𝓝[≠] p] g := by
  have hp : p ≠ 1 := by rintro rfl; simp at ht
  obtain ⟨g, hg, he⟩ := zeta_principal_part p
  refine ⟨fun z ↦ (analyticOrderNatAt riemannZeta p : ℂ) - (z - p) * g z,
    analyticAt_const.fun_sub ((analyticAt_id.fun_sub analyticAt_const).fun_mul hg),
    by simp, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with z hz (hn : z ≠ p)
  simp only [ite_eq_right hp, neg_div, ← logDeriv_apply] at hz
  have hh : logDeriv riemannZeta z = (analyticOrderNatAt riemannZeta p : ℂ) / (z - p) -
      g z := by linear_combination -hz
  rw [hh, mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

private theorem c_upper {D lam ε : ℝ} (hD : 0 ≤ D) (hDl : D ≤ lam) :
    cStar D + ε ≤ cStar lam + ε :=
  add_le_add (cStar_mono hD hDl) le_rfl

/-- A quantitative surplus valid even when the normalized gaps tend to zero. -/
theorem two_pole_uniform_margin {lam ε : ℝ} (hl : lam < 2 / Real.pi)
    (he : 0 < ε) (he' : ε < 2 - cStar lam) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 2 / (cStar lam + ε) - 1 ∧
      ∀ D ∈ Icc 0 lam, ∀ x ∈ Icc (-D / 2) (D / 2),
        1 + η ≤ twoPoleKernel (cStar D + ε) D x := by
  let C := cStar lam + ε
  have hC : 0 < C := add_pos_of_nonneg_of_pos (cStar_nonneg _) he
  have hC2 : C < 2 := by dsimp [C]; linarith
  let η := min (ε * (2 - C) / 8) (2 / C - 1)
  have hη : 0 < η :=
    lt_min (div_pos (mul_pos he (sub_pos.mpr hC2)) (by norm_num))
      (sub_pos.mpr ((one_lt_div hC).mpr hC2))
  refine ⟨η, hη, min_le_right _ _, ?_⟩
  intro D hD x hx
  let c := cStar D + ε
  have hc : 0 < c := add_pos_of_nonneg_of_pos (cStar_nonneg _) he
  have hcC : c ≤ C := c_upper hD.1 hD.2
  have hc2 := hcC.trans_lt hC2
  refine (le_min ?_ ?_).trans (twoPoleKernel_ge_min_endpoints hc hD.1 hx.1 hx.2)
  · rw [twoPoleKernel_at_zero, le_div_iff₀ (by positivity)]
    have hPD : Real.pi * D < 2 := by
      have hp := (lt_div_iff₀ Real.pi_pos).mp (hD.2.trans_lt hl)
      linarith
    have hP0 : 0 ≤ Real.pi * D := mul_nonneg Real.pi_pos.le hD.1
    have hden : c ^ 2 + Real.pi ^ 2 * D ^ 2 ≤ 8 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc2.le) (show 0 ≤ 2 + c by linarith),
        mul_nonneg (sub_nonneg.mpr hPD.le) (show 0 ≤ 2 + Real.pi * D by linarith)]
    have hdif : 4 * c - (c^2 + Real.pi^2 * D^2) = ε * (4 - c - cStar D) := by
      dsimp [c]
      nlinarith [cStar_sq_eq hD.1 (hD.2.trans_lt hl)]
    have hmul := mul_le_mul_of_nonneg_right
      (show 2 - C ≤ 4 - c - cStar D by linarith [cStar_lt_two hD.1 (hD.2.trans_lt hl)]) he.le
    have hh := mul_le_mul_of_nonneg_left hden hη.le
    have hη' : η ≤ ε * (2 - C) / 8 := min_le_left _ _
    nlinarith
  · have hbound : (2 : ℝ) / C ≤ 2 / c :=
      div_le_div_of_nonneg_left (by norm_num) hc hcC
    have hη' : η ≤ 2 / C - 1 := min_le_right _ _
    exact (show 1 + η ≤ 2 / c by linarith).trans (twoPoleKernel_at_endpoint_gt hc D).le

private theorem zeroKernel_nonneg {s : ℂ} (hs : 1 / 2 ≤ s.re) (ρ : NontrivialZero) :
    0 ≤ zeroKernel s ρ :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hs)) (by positivity)

private theorem zeroKernel_ge_atHeight {x t u : ℝ} (hx : 0 < x) (hu : 0 < u)
    {ρ : NontrivialZero} (hρ : ρ.1 = atHeight 0 u) :
    x / (x^2 + (t - u)^2) ≤ zeroKernel (atHeight x t) ρ := by
  have hpos := analyticOrderNatAt_riemannZeta_pos ρ.2.1
    (show 0 < ρ.1.im by simpa [hρ] using hu)
  have hm : (1 : ℝ) ≤ analyticOrderNatAt riemannZeta ρ.1 := by exact_mod_cast hpos
  unfold zeroKernel
  have him : ρ.1.im = u := by rw [hρ, atHeight_im]
  rw [atHeight_re, atHeight_im, him, add_sub_cancel_left]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using mul_le_mul_of_nonneg_right hm hx.le

private theorem archimedean_small_error (h : DigammaVerticalEstimate) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a : ℝ in atTop, 4 ≤ gapScale a ∧ 0 < a ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc a (a + 1),
        |(2 / gapScale a) * archimedeanTerm (atHeight x t) - 1| < η := by
  obtain ⟨A, hA, t₀, h₀⟩ := h
  have hscale : Tendsto gapScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hth : ∀ᶠ a : ℝ in atTop, max 1 (max t₀ ((A + 5) / η + 1)) ≤ a :=
    eventually_ge_atTop _
  filter_upwards [hscale.eventually_ge_atTop 4, hth] with a hL ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have hap : 0 < a := by linarith
  have ha0 : t₀ ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have habig := (le_max_right t₀ ((A + 5) / η + 1)).trans ((le_max_right (1 : ℝ) _).trans ha)
  refine ⟨hL, hap, ?_⟩
  intro x hx t ht
  let s := atHeight x t
  have htp : 0 < t := hap.trans_le ht.1
  have hδ := h₀ (1 / 2 + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ t (ha0.trans ht.1)
  have hδ' : |(digamma (s / 2)).re - Real.log (t / 2)| ≤ A / t := hδ
  have h_inv (z : ℂ) (hz : z.im = t) : |(z⁻¹).re| ≤ 1 / t := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_inv, one_div]
    have hnorm : t ≤ ‖z‖ := by simpa [hz, abs_of_pos htp] using Complex.abs_im_le_norm z
    exact (inv_le_inv₀ (htp.trans_le hnorm) htp).mpr hnorm
  have hi₀ : |(s⁻¹).re| ≤ 1 / t := h_inv s (atHeight_im x t)
  have hi₁ : |((s - 1)⁻¹).re| ≤ 1 / t := h_inv (s - 1) (by simp [s])
  have hlog : Real.log (t / 2) - Real.log Real.pi - gapScale a = Real.log (t / a) := by
    have hp := Real.pi_pos.ne'
    rw [gapScale, Real.log_div (by positivity : t ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div hap.ne' (by positivity : 2 * Real.pi ≠ 0),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp, Real.log_div htp.ne' hap.ne']
    ring
  have hta : 1 ≤ t / a := (one_le_div hap).mpr ht.1
  have hlog_bound : |Real.log (t / a)| ≤ 1 / a := by
    rw [abs_of_nonneg (Real.log_nonneg hta)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    apply (le_div_iff₀ hap).mpr
    rw [sub_mul, div_mul_cancel₀ _ hap.ne', one_mul]
    linarith [ht.2]
  have hmain : |2 * archimedeanTerm s - gapScale a| ≤ (A + 5) / a := by
    have heq : 2 * archimedeanTerm s - gapScale a =
        (2 * (s⁻¹).re + 2 * ((s - 1)⁻¹).re) +
          ((digamma (s / 2)).re - Real.log (t / 2)) + Real.log (t / a) := by
      simp only [archimedeanTerm, add_re, sub_re, div_ofNat_re, ofReal_re]
      linarith
    rw [heq]
    have hi : 1 / t ≤ 1 / a := div_le_div_of_nonneg_left (by norm_num) hap ht.1
    have hd : A / t ≤ A / a := div_le_div_of_nonneg_left hA hap ht.1
    have hh := abs_add_le (2 * (s⁻¹).re) (2 * ((s - 1)⁻¹).re)
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    have h1 := abs_add_le (2 * (s⁻¹).re + 2 * ((s - 1)⁻¹).re)
      ((digamma (s / 2)).re - Real.log (t / 2))
    have h2 := abs_add_le ((2 * (s⁻¹).re + 2 * ((s - 1)⁻¹).re) +
      ((digamma (s / 2)).re - Real.log (t / 2))) (Real.log (t / a))
    rw [add_div]
    linarith [show (5 : ℝ) / a = 5 * (1 / a) by ring]
  have hLt : 0 < gapScale a := by linarith
  rw [show 2 / gapScale a * archimedeanTerm s - 1 =
    (2 * archimedeanTerm s - gapScale a) / gapScale a by field_simp, abs_div, abs_of_pos hLt]
  apply (div_le_div_of_nonneg_right hmain hLt.le).trans_lt
  have hsmall : (A + 5) / a < η := by
    apply (div_lt_iff₀ hap).mpr
    have h := (div_lt_iff₀ hη).mp (show (A + 5) / η < a by linarith)
    nlinarith
  exact (div_le_self (by positivity) (by linarith)).trans_lt hsmall

private theorem scaled_pole {L u v : ℝ} (hL : 0 < L) (hu : 0 < u) :
    (2 / L) * (u / (u^2 + v^2)) = 2 * (L * u) / ((L * u)^2 + (L * v)^2) := by
  have hp : 0 < u^2 + v^2 := by positivity
  rw [show (L * u)^2 + (L * v)^2 = L^2 * (u^2 + v^2) by ring]
  field_simp

private theorem scaled_pair {L u a b t : ℝ} (hL : 0 < L) (hu : 0 < u) :
    (2 / L) * (u / (u^2 + (t - a)^2) + u / (u^2 + (t - b)^2)) =
      twoPoleKernel (L * u) ((b - a) * L / (2 * Real.pi))
        ((t - (a + b) / 2) * L / (2 * Real.pi)) := by
  let D := (b - a) * L / (2 * Real.pi)
  let X := (t - (a + b) / 2) * L / (2 * Real.pi)
  have hminus : 2 * Real.pi * (X - D / 2) = L * (t - b) := by
    dsimp [D, X]
    field_simp [Real.pi_pos.ne']
    ring
  have hplus : 2 * Real.pi * (X + D / 2) = L * (t - a) := by
    dsimp [D, X]
    field_simp [Real.pi_pos.ne']
    ring
  change _ = twoPoleKernel _ D X
  rw [twoPoleKernel, hminus, hplus, mul_add, scaled_pole hL hu, scaled_pole hL hu, add_comm]

/-- The critical-line edge and the other three edges have the signs needed for the trap.
The eventual height is uniform in the consecutive pair, including arbitrarily short gaps. -/
theorem zeta_trap_boundary_signs (rh : RiemannHypothesis) (hh : XiHadamardLogDerivative)
    (hd : DigammaVerticalEstimate) {lam ε : ℝ} (hl : lam < 2 / Real.pi)
    (he : 0 < ε) (he' : ε < 2 - cStar lam) :
    ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, ConsecutiveCriticalZeros a b → normalizedGap a b ≤ lam →
      let w := (cStar (normalizedGap a b) + ε) / gapScale a
      0 < w ∧
      (∀ t ∈ Ioo a b, (logDeriv riemannZeta (atHeight 0 t)).re < 0) ∧
      (∀ t ∈ Icc a b, 0 < (logDeriv riemannZeta (atHeight w t)).re) ∧
      (∀ u ∈ Ioc 0 w, 0 < (logDeriv riemannZeta (atHeight u a)).re ∧
        0 < (logDeriv riemannZeta (atHeight u b)).re) := by
  classical
  obtain ⟨η, hη, hηC, hmargin⟩ := two_pole_uniform_margin hl he he'
  let δ := min η (1 / 2)
  have hδ : 0 < δ := lt_min hη (by norm_num)
  filter_upwards [archimedean_small_error hd hδ] with a ha
  obtain ⟨hL4, ha0, haerr⟩ := ha
  intro b hab hD
  let L := gapScale a
  let D := normalizedGap a b
  let c := cStar D + ε
  let C := cStar lam + ε
  let w := c / L
  have hL : 0 < L := by dsimp [L]; linarith
  have hD0 : 0 ≤ D := div_nonneg (mul_nonneg (sub_nonneg.mpr hab.2.1.le) hL.le) (by positivity)
  have hc : 0 < c := add_pos_of_nonneg_of_pos (cStar_nonneg D) he
  have hcC : c ≤ C := c_upper hD0 hD
  have hC : 0 < C := hc.trans_le hcC
  have hC2 : C < 2 := by dsimp [C]; linarith
  have hw := div_pos hc hL
  have hw2 : w ≤ 1 / 2 := by
    apply (div_le_iff₀ hL).mpr
    dsimp [L] at *
    linarith
  have hgap1 : b ≤ a + 1 := by
    have h := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mp
      (show (b - a) * L / (2 * Real.pi) < 2 / Real.pi from hD.trans_lt hl)
    have heq : (2 / Real.pi) * (2 * Real.pi) = 4 := by
      field_simp
      norm_num
    have h' : (b - a) * L < 4 := h.trans_eq heq
    by_contra! hn
    have hn' : 4 ≤ (b - a) * L := by
      simpa using mul_le_mul (show 1 ≤ b - a by linarith) hL4 (by norm_num) (by linarith)
    linarith
  have hanchor : xi (atHeight 0 ((a + b) / 2)) ≠ 0 :=
    xi_ne_zero_of_zeta_ne_zero (by simp) (ne_one_atHeight (by linarith [hab.2.1]))
      (hab.2.2.2.2 _ ⟨by linarith [hab.2.1], by linarith [hab.2.1]⟩)
  obtain ⟨ρa, hra⟩ := zeroIndex ha0 hab.2.2.1
  have hb0 := ha0.trans hab.2.1
  obtain ⟨ρb, hrb⟩ := zeroIndex hb0 hab.2.2.2.1
  have hne : ρa ≠ ρb := by
    intro heq
    have hae : atHeight 0 a = atHeight 0 b := hra.symm.trans (heq ▸ hrb)
    have h := congrArg Complex.im hae
    exact hab.2.1.ne (by simpa using h)
  have harch (u t : ℝ) (hu : u ∈ Icc 0 w) (ht : t ∈ Icc a b) :
      |(2 / L) * archimedeanTerm (atHeight u t) - 1| < δ :=
    haerr u ⟨hu.1, hu.2.trans hw2⟩ t ⟨ht.1, ht.2.trans hgap1⟩
  have hreg (u t : ℝ) (hu : 0 < u) (ht : t ∈ Icc a b) :
      Summable (zeroKernel (atHeight u t)) ∧
        (logDeriv riemannZeta (atHeight u t)).re =
          (∑' ρ, zeroKernel (atHeight u t) ρ) - archimedeanTerm (atHeight u t) := by
    let s := atHeight u t
    have hs : 0 < s.re := by simpa [s] using (show 0 < 1 / 2 + u by linarith)
    have h1 : s ≠ 1 := ne_one_atHeight (ha0.trans_le ht.1)
    have hz : riemannZeta s ≠ 0 := LegendreConjecture.zetaZeroFree_of_riemannHypothesis rh s
      (by simp [s, hu])
    obtain ⟨hS, hE⟩ := xi_logDeriv_re_eq_tsum rh hh (xi_ne_zero_of_zeta_ne_zero hs h1 hz)
      hanchor (by simp)
    refine ⟨hS, ?_⟩
    rw [xi_logDeriv_eq hs h1 hz, add_re] at hE
    exact eq_sub_of_add_eq hE
  have hpositive (u t : ℝ) (hu : u ∈ Ioc 0 w) (ht : t ∈ Icc a b)
      (hlower : 1 + η ≤ (2 / L) * ∑' ρ, zeroKernel (atHeight u t) ρ) :
      0 < (logDeriv riemannZeta (atHeight u t)).re := by
    have harch' := (abs_lt.mp (harch u t ⟨hu.1.le, hu.2⟩ ht)).2
    have hdη : δ ≤ η := min_le_left _ _
    have hs : 0 < (2 / L) * (logDeriv riemannZeta (atHeight u t)).re := by
      rw [(hreg u t hu.1 ht).2, mul_sub]
      linarith
    exact pos_of_mul_pos_right hs (by positivity)
  refine ⟨hw, ?_, ?_, ?_⟩
  · intro t ht
    have hza : riemannZeta (atHeight 0 t) ≠ 0 := hab.2.2.2.2 t ht
    have hx := xi_logDeriv_re_eq_zero (s := atHeight 0 t) (by simp)
    rw [xi_logDeriv_eq (by simp) (ne_one_atHeight (ha0.trans ht.1)) hza, add_re] at hx
    have ha' := (abs_lt.mp (harch 0 t ⟨le_rfl, hw.le⟩ ⟨ht.1.le, ht.2.le⟩)).1
    have hd' : δ ≤ 1 / 2 := min_le_right _ _
    have hmul : 0 < (2 / L) * archimedeanTerm (atHeight 0 t) := by linarith
    have hpos := pos_of_mul_pos_right hmul (by positivity : 0 ≤ 2 / L)
    change _ + archimedeanTerm (atHeight 0 t) = 0 at hx
    linarith
  · intro t ht
    apply hpositive w t ⟨hw, le_rfl⟩ ht
    have hs := (hreg w t hw ht).1
    have hsum := hs.sum_le_tsum {ρa, ρb}
      (fun ρ _ ↦ zeroKernel_nonneg (s := atHeight w t)
        (by simpa only [atHeight_re, le_add_iff_nonneg_right] using (show 0 ≤ w from hw.le)) ρ)
    rw [Finset.sum_pair hne] at hsum
    have hend := (add_le_add (zeroKernel_ge_atHeight hw ha0 hra)
      (zeroKernel_ge_atHeight hw hb0 hrb)).trans hsum
    have heq : L * w = c := by dsimp [w]; field_simp
    have hsc := scaled_pair (a := a) (b := b) (t := t) hL hw
    rw [heq] at hsc
    let X := (t - (a + b) / 2) * L / (2 * Real.pi)
    have hx : X ∈ Icc (-D / 2) (D / 2) := by
      refine ⟨?_, ?_⟩
      · change -((b - a) * L / (2 * Real.pi)) / 2 ≤ X
        have heq' : -((b - a) * L / (2 * Real.pi)) / 2 =
            ((a - (a + b) / 2) * L / (2 * Real.pi)) := by ring
        rw [heq']
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hL.le) (by positivity)
      · change X ≤ ((b - a) * L / (2 * Real.pi)) / 2
        have heq' : ((b - a) * L / (2 * Real.pi)) / 2 =
            ((b - (a + b) / 2) * L / (2 * Real.pi)) := by ring
        rw [heq']
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [ht.2]) hL.le) (by positivity)
    have hbnd := mul_le_mul_of_nonneg_left hend (by positivity : 0 ≤ 2 / L)
    rw [hsc] at hbnd
    exact (hmargin D ⟨hD0, hD⟩ X hx).trans hbnd
  · intro u hu
    have edge (t : ℝ) (ht : t ∈ Icc a b) (ht0 : 0 < t) (ρ : NontrivialZero)
        (hr : ρ.1 = atHeight 0 t) :
        0 < (logDeriv riemannZeta (atHeight u t)).re := by
      apply hpositive u t hu ht
      have hsum := (hreg u t hu.1 ht).1.le_tsum ρ
        (fun σ _ ↦ zeroKernel_nonneg (s := atHeight u t) (by simp [hu.1.le]) σ)
      have hpole := (zeroKernel_ge_atHeight hu.1 ht0 hr).trans hsum
      have hs : L * u ≤ C := (mul_le_mul_of_nonneg_left hu.2 hL.le).trans
        (show L * w ≤ C by
          have heq : L * w = c := by dsimp [w]; field_simp
          exact heq.trans_le hcC)
      have hdiv : 2 / C ≤ 2 / (L * u) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hL hu.1) hs
      have heq : (2 / L) * (u / (u^2 + (t - t)^2)) = 2 / (L * u) := by
        simp only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero]
        field_simp [hL.ne', hu.1.ne']
      have hbnd := mul_le_mul_of_nonneg_left hpole (by positivity : 0 ≤ 2 / L)
      rw [heq] at hbnd
      exact (show 1 + η ≤ 2 / C by linarith).trans (hdiv.trans hbnd)
    exact ⟨edge a ⟨le_rfl, hab.2.1.le⟩ ha0 ρa hra, edge b ⟨hab.2.1.le, le_rfl⟩ hb0 ρb hrb⟩

/-- The logarithmic derivative with the two endpoint poles removed. -/
noncomputable def clearedTrap (a b : ℝ) (s : ℂ) : ℂ :=
  let p := atHeight 0 a
  let q := atHeight 0 b
  if s = p then (p - q) * (analyticOrderNatAt riemannZeta p : ℂ)
  else if s = q then (q - p) * (analyticOrderNatAt riemannZeta q : ℂ)
  else (s - p) * (s - q) * logDeriv riemannZeta s

private theorem atHeight_inj_height {a b : ℝ} (h : a ≠ b) :
    atHeight 0 a ≠ atHeight 0 b := by
  intro he
  exact h (by simpa using congrArg Complex.im he)

private theorem clearedTrap_analyticAt_endpoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    AnalyticAt ℂ (clearedTrap a b) (atHeight 0 a) ∧
      AnalyticAt ℂ (clearedTrap a b) (atHeight 0 b) := by
  let p := atHeight 0 a
  let q := atHeight 0 b
  have hpq : p ≠ q := atHeight_inj_height hab
  obtain ⟨f, hf, hfval, heq⟩ := zeta_logDeriv_cleared_pole (p := p) (by simpa [p] using ha)
  obtain ⟨g, hg, hgval, heq'⟩ := zeta_logDeriv_cleared_pole (p := q) (by simpa [q] using hb)
  constructor
  · have h : AnalyticAt ℂ (fun s ↦ (s - q) * f s) p :=
      (analyticAt_id.fun_sub analyticAt_const).fun_mul hf
    apply h.congr
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [heq, self_mem_nhdsWithin,
        (eventually_ne_nhds hpq).filter_mono nhdsWithin_le_nhds] with s hs (hsp : s ≠ p) hsq
      change (s - p) * logDeriv riemannZeta s = f s at hs
      simp only [clearedTrap, show atHeight 0 a = p from rfl, show atHeight 0 b = q from rfl,
        ite_eq_right hsp, ite_eq_right hsq, ← hs]
      ring
    · simp [clearedTrap, p, q, hfval]
  · have h : AnalyticAt ℂ (fun s ↦ (s - p) * g s) q :=
      (analyticAt_id.fun_sub analyticAt_const).fun_mul hg
    apply h.congr
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [heq', self_mem_nhdsWithin,
        (eventually_ne_nhds hpq.symm).filter_mono nhdsWithin_le_nhds] with s hs (hsq : s ≠ q) hsp
      change (s - q) * logDeriv riemannZeta s = g s at hs
      simp only [clearedTrap, show atHeight 0 a = p from rfl, show atHeight 0 b = q from rfl,
        ite_eq_right hsp, ite_eq_right hsq, ← hs]
      ring
    · simp [clearedTrap, p, q, hgval, atHeight_inj_height hab.symm]

/-- The two corner poles can be cleared on the full closed rectangle. The analytic
extension has nonzero endpoint values and its interior zeros are precisely those of ζ′. -/
theorem zeta_trap_clear_corners (rh : RiemannHypothesis) {a b w : ℝ}
    (hab : ConsecutiveCriticalZeros a b) :
    (∀ u ∈ Icc 0 w, ∀ t ∈ Icc a b, AnalyticAt ℂ (clearedTrap a b) (atHeight u t)) ∧
      clearedTrap a b (atHeight 0 a) = (atHeight 0 a - atHeight 0 b) *
        (analyticOrderNatAt riemannZeta (atHeight 0 a) : ℂ) ∧
      clearedTrap a b (atHeight 0 b) = (atHeight 0 b - atHeight 0 a) *
        (analyticOrderNatAt riemannZeta (atHeight 0 b) : ℂ) ∧
      (∀ u ∈ Ioc 0 w, ∀ t ∈ Ioo a b, clearedTrap a b (atHeight u t) = 0 ↔
        deriv riemannZeta (atHeight u t) = 0) := by
  obtain ⟨ha, hab, hza, hzb, hz⟩ := hab
  have hb := ha.trans hab
  have hab' := atHeight_inj_height hab.ne
  have hpos (u t : ℝ) (hu : 0 < u) : riemannZeta (atHeight u t) ≠ 0 :=
    LegendreConjecture.zetaZeroFree_of_riemannHypothesis rh _ (by simp [hu])
  have hneq (u t : ℝ) (hu : 0 < u) (r : ℝ) : atHeight u t ≠ atHeight 0 r := by
    intro hs
    have h := congrArg Complex.re hs
    simp only [atHeight_re, add_right_inj] at h
    linarith
  refine ⟨?_, by simp [clearedTrap], by simp [clearedTrap, hab'.symm], ?_⟩
  · intro u hu t ht
    let s := atHeight u t
    let p := atHeight 0 a
    let q := atHeight 0 b
    rcases eq_or_ne s p with hsp | hsp
    · rw [show atHeight u t = p from hsp]
      exact (clearedTrap_analyticAt_endpoint ha hb hab.ne).1
    rcases eq_or_ne s q with hsq | hsq
    · rw [show atHeight u t = q from hsq]
      exact (clearedTrap_analyticAt_endpoint ha hb hab.ne).2
    have hn : riemannZeta s ≠ 0 := by
      rcases hu.1.eq_or_lt with heq | hlt
      · have ht₁ : a < t := lt_of_le_of_ne ht.1 (by
          rintro rfl
          exact hsp (by simp [s, p, ← heq]))
        have ht₂ : t < b := lt_of_le_of_ne ht.2 (by
          rintro rfl
          exact hsq (by simp [s, q, ← heq]))
        simpa [s, ← heq] using hz t ⟨ht₁, ht₂⟩
      · exact hpos u t hlt
    have h : AnalyticAt ℂ riemannZeta s :=
      analyticOn_riemannZeta s (by simpa using ne_one_atHeight (x := u) (ha.trans_le ht.1))
    have hlog : AnalyticAt ℂ (logDeriv riemannZeta) s := h.deriv.div h hn
    have hprod : AnalyticAt ℂ (fun z ↦ (z - p) * (z - q) * logDeriv riemannZeta z) s :=
      ((analyticAt_id.fun_sub analyticAt_const).fun_mul
        (analyticAt_id.fun_sub analyticAt_const)).fun_mul hlog
    apply hprod.congr
    filter_upwards [eventually_ne_nhds hsp, eventually_ne_nhds hsq] with z hzp hzq
    simp [clearedTrap, ← show p = atHeight 0 a from rfl, ← show q = atHeight 0 b from rfl, hzp, hzq]
  · intro u hu t _
    simp [clearedTrap, hneq u t hu.1 a, hneq u t hu.1 b, logDeriv_apply,
      hpos u t hu.1, sub_eq_zero]

/-- A nondecreasing enumeration of positive critical-line zeta ordinates with multiplicity. -/
structure PositiveZeroOrdinates where
  ordinate : ℕ → ℝ
  monotone_ordinate : Monotone ordinate
  tendsTo : Tendsto ordinate atTop atTop
  is_zero : ∀ n, 0 < ordinate n ∧ riemannZeta (atHeight 0 (ordinate n)) = 0
  multiplicity : ∀ t > 0,
    Nat.card {n // ordinate n = t} = analyticOrderNatAt riemannZeta (atHeight 0 t)

/-- The source-level BGMM positive lower density, at each strict threshold above 0.6039
in the global counting convention of their equation (4). -/
def BGMMSmallSpacings (γ : PositiveZeroOrdinates) : Prop :=
  ∀ lam : ℝ, 6039 / 10000 < lam → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ T : ℝ in atTop, ∃ S : Finset ℕ,
      δ * (Nat.card {n // γ.ordinate n ≤ T} : ℝ) ≤ (S.card : ℝ) ∧
      ∀ n ∈ S, γ.ordinate n ≤ T ∧
        γ.ordinate (n + 1) - γ.ordinate n ≤ 2 * Real.pi * lam / Real.log T

/-- The source-level Durkan–Pearce-Crump Theorem 2, in the dyadic convention of
arXiv:2610.28527v2. The positive constant may depend on the strict threshold. -/
def DPCSmallSpacings (γ : PositiveZeroOrdinates) : Prop :=
  ∀ lam : ℝ, 1 / 2 < lam → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ T : ℝ in atTop, ∃ S : Finset ℕ, δ * T * Real.log T ≤ (S.card : ℝ) ∧
      ∀ n ∈ S, T ≤ γ.ordinate n ∧ γ.ordinate (n + 1) ≤ 2 * T ∧
        (γ.ordinate (n + 1) - γ.ordinate n) * Real.log (γ.ordinate n) /
          (2 * Real.pi) < lam

theorem consecutiveCriticalZeros_of_ordinates (γ : PositiveZeroOrdinates) {n : ℕ}
    (hn : γ.ordinate n < γ.ordinate (n + 1)) :
    ConsecutiveCriticalZeros (γ.ordinate n) (γ.ordinate (n + 1)) := by
  refine ⟨(γ.is_zero n).1, hn, (γ.is_zero n).2, (γ.is_zero (n + 1)).2, ?_⟩
  intro t ht hzero
  have ht0 := (γ.is_zero n).1.trans ht.1
  have hm := analyticOrderNatAt_riemannZeta_pos hzero (by simpa using ht0)
  rw [← γ.multiplicity t ht0] at hm
  obtain ⟨⟨k, hk⟩⟩ := (Nat.card_pos_iff.mp hm).1
  by_cases hkn : k ≤ n
  · have h := γ.monotone_ordinate hkn
    change γ.ordinate k = t at hk
    rw [hk] at h
    exact ht.1.not_ge h
  · have h := γ.monotone_ordinate (show n + 1 ≤ k by omega)
    change γ.ordinate k = t at hk
    rw [hk] at h
    exact ht.2.not_ge h

/-- Replacing log(a) with the trap's log(a/(2π)) only decreases a nonnegative gap. -/
theorem normalizedGap_le_log_ordinate {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    normalizedGap a b ≤ (b - a) * Real.log a / (2 * Real.pi) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hp1 : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  unfold normalizedGap gapScale
  have hlog : Real.log (a / (2 * Real.pi)) ≤ Real.log a :=
    (Real.log_le_log (div_pos ha hp) (div_le_self ha.le hp1.le))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hab)) hp.le

theorem DPCSmallSpacings.normalized {γ : PositiveZeroOrdinates} (h : DPCSmallSpacings γ)
    {lam : ℝ} (hlam : 1 / 2 < lam) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∃ S : Finset ℕ,
      δ * T * Real.log T ≤ (S.card : ℝ) ∧
      ∀ n ∈ S, T ≤ γ.ordinate n ∧ γ.ordinate (n + 1) ≤ 2 * T ∧
        normalizedGap (γ.ordinate n) (γ.ordinate (n + 1)) < lam := by
  obtain ⟨δ, hδ, hf⟩ := h lam hlam
  refine ⟨δ, hδ, hf.mono ?_⟩
  intro T hT
  obtain ⟨S, hS, hmem⟩ := hT
  refine ⟨S, hS, fun n hn ↦ ?_⟩
  obtain ⟨ha, hb, hg⟩ := hmem n hn
  exact ⟨ha, hb, (normalizedGap_le_log_ordinate (γ.is_zero n).1
    (γ.monotone_ordinate (Nat.le_succ n))).trans_lt hg⟩

theorem BGMMSmallSpacings.normalized {γ : PositiveZeroOrdinates} (h : BGMMSmallSpacings γ)
    {lam : ℝ} (hlam : 6039 / 10000 < lam) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∃ S : Finset ℕ,
      δ * (Nat.card {n // γ.ordinate n ≤ T} : ℝ) ≤ (S.card : ℝ) ∧
      ∀ n ∈ S, γ.ordinate n ≤ T ∧ normalizedGap (γ.ordinate n) (γ.ordinate (n + 1)) ≤ lam := by
  obtain ⟨δ, hδ, hT⟩ := h lam hlam
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hT, eventually_gt_atTop (1 : ℝ)] with T hT hT1
  obtain ⟨S, hS, hmem⟩ := hT
  refine ⟨S, hS, fun n hn ↦ ?_⟩
  obtain ⟨ha, hg⟩ := hmem n hn
  refine ⟨ha, (normalizedGap_le_log_ordinate (γ.is_zero n).1
    (γ.monotone_ordinate (Nat.le_succ n))).trans ?_⟩
  have hL := Real.log_pos hT1
  have hp : 0 < 2 * Real.pi := by positivity
  have hg' := (le_div_iff₀ hL).mp hg
  apply (div_le_iff₀ hp).mpr
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (γ.is_zero n).1 ha)
    (sub_nonneg.mpr (γ.monotone_ordinate (Nat.le_succ n)))).trans (by linarith)

/-- The open height intervals of unequal positive-length consecutive spacings are disjoint. -/
theorem disjoint_consecutive_spacing_heights (γ : PositiveZeroOrdinates) {m n : ℕ}
    (hmn : m ≠ n) :
    Disjoint (Ioo (γ.ordinate m) (γ.ordinate (m + 1)))
      (Ioo (γ.ordinate n) (γ.ordinate (n + 1))) := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact Set.disjoint_left.mpr fun t ht ht' ↦
      (ht.2.trans_le (γ.monotone_ordinate (Nat.succ_le_of_lt h))).not_ge ht'.1.le
  · exact Set.disjoint_left.mpr fun t ht ht' ↦
      (ht'.2.trans_le (γ.monotone_ordinate (Nat.succ_le_of_lt h))).not_ge ht.1.le

private noncomputable def comparisonRatio (a b r : ℝ) (s : ℂ) : ℂ :=
  (s - atHeight r ((a + b) / 2)) / ((s - atHeight 0 a) * (s - atHeight 0 b))

private theorem same_halfPlane_quotient {f g : ℂ} (h : 0 < f.re * g.re) :
    f / g ∈ Complex.slitPlane := by
  have hg : g ≠ 0 := by rintro rfl; simp at h
  rw [Complex.mem_slitPlane_iff]
  by_contra! hn
  have he := congrArg Complex.re (div_mul_cancel₀ f hg)
  simp only [mul_re, hn.2, zero_mul, sub_zero] at he
  have hle := mul_nonpos_of_nonpos_of_nonneg hn.1 (sq_nonneg g.re)
  apply h.not_ge
  calc
    f.re * g.re = (f / g).re * g.re ^ 2 := by rw [← he]; ring
    _ ≤ 0 := hle

private theorem comparisonRatio_re (a b r u t : ℝ) :
    (comparisonRatio a b r (atHeight u t)).re =
      ((u - r) * (u^2 + (t - a) * (b - t)) + 2 * u * (t - (a + b) / 2)^2) /
        normSq ((atHeight u t - atHeight 0 a) * (atHeight u t - atHeight 0 b)) := by
  unfold comparisonRatio
  rw [Complex.div_re, ← add_div]
  congr 1
  simp only [mul_re, mul_im, sub_re, sub_im, atHeight_re, atHeight_im]
  ring

private theorem pole_product_ne_zero {a b u t : ℝ} (h : 0 < u ∨ t ∈ Ioo a b) :
    (atHeight u t - atHeight 0 a) * (atHeight u t - atHeight 0 b) ≠ 0 := by
  apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> intro he
  · rcases h with hu | ht
    · have he' := congrArg Complex.re he
      simp only [atHeight_re] at he'
      linarith
    · exact ht.1.ne' (by simpa using congrArg Complex.im he)
  · rcases h with hu | ht
    · have he' := congrArg Complex.re he
      simp only [atHeight_re] at he'
      linarith
    · exact ht.2.ne (by simpa using congrArg Complex.im he)

private theorem comparisonRatio_left {a b r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo a b) :
    (comparisonRatio a b r (atHeight 0 t)).re < 0 := by
  rw [comparisonRatio_re]
  apply div_neg_of_neg_of_pos _ (normSq_pos.mpr (pole_product_ne_zero (Or.inr ht)))
  convert mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr)
    (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) using 1
  ring

private theorem comparisonRatio_right {a b r w t : ℝ}
    (hr : 0 < r) (hrw : r < w) (ht : t ∈ Icc a b) :
    0 < (comparisonRatio a b r (atHeight w t)).re := by
  have hw := hr.trans hrw
  rw [comparisonRatio_re]
  apply div_pos _ (normSq_pos.mpr (pole_product_ne_zero (Or.inl hw)))
  have hprod : 0 ≤ (t - a) * (b - t) := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hrw)
    (add_pos_of_pos_of_nonneg (by positivity) hprod)) (by positivity)

private theorem comparisonRatio_horizontal {a b r u t : ℝ} (hab : a < b)
    (hr : 0 < r) (hrd : r ≤ b - a) (hu : 0 < u) (ht : t = a ∨ t = b) :
    0 < (comparisonRatio a b r (atHeight u t)).re := by
  rw [comparisonRatio_re]
  apply div_pos _ (normSq_pos.mpr (pole_product_ne_zero (Or.inl hu)))
  have hsmall : r^2 ≤ (b - a)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrd) (show 0 ≤ b - a + r by linarith)]
  have hmain : 0 < u^2 - r*u + (b-a)^2/2 := by
    nlinarith [sq_nonneg (u - r / 2), sq_pos_of_pos (sub_pos.mpr hab)]
  have heq : (u - r) * (u^2 + (t - a) * (b - t)) + 2 * u * (t - (a + b) / 2)^2 =
      u * (u^2 - r*u + (b-a)^2/2) := by rcases ht with rfl | rfl <;> ring
  rw [heq]
  exact mul_pos hu hmain

private theorem clearedTrap_corner_compare {a b r t : ℝ} (ha : 0 < a) (hab : a < b)
    (hza : riemannZeta (atHeight 0 a) = 0) (hzb : riemannZeta (atHeight 0 b) = 0)
    (ht : t = a ∨ t = b) :
    clearedTrap a b (atHeight 0 t) / (atHeight 0 t - atHeight r ((a + b) / 2)) ∈
      Complex.slitPlane := by
  let P := atHeight 0 t - atHeight r ((a + b) / 2)
  have hP : P ≠ 0 := by
    intro hz
    have hh := congrArg Complex.im hz
    simp only [P, sub_im, atHeight_im, zero_im] at hh
    rcases ht with rfl | rfl <;> linarith
  apply Complex.mem_slitPlane_iff.mpr
  left
  change 0 < (clearedTrap a b (atHeight 0 t) / P).re
  rw [Complex.div_re, ← add_div]
  apply div_pos _ (normSq_pos.mpr hP)
  have hne := atHeight_inj_height hab.ne.symm
  rcases ht with ht | ht
  · subst t
    have hm : (0 : ℝ) < analyticOrderNatAt riemannZeta (atHeight 0 a) := by
      exact_mod_cast analyticOrderNatAt_riemannZeta_pos hza (by simpa using ha)
    have hmul : 0 < ((a - b) * (analyticOrderNatAt riemannZeta (atHeight 0 a) : ℝ)) *
        (a - (a + b) / 2) :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hab) hm) (by linarith)
    simpa [clearedTrap, P, mul_re, mul_im] using hmul
  · subst t
    have hm : (0 : ℝ) < analyticOrderNatAt riemannZeta (atHeight 0 b) := by
      exact_mod_cast analyticOrderNatAt_riemannZeta_pos hzb (by simpa using ha.trans hab)
    have hmul : 0 < ((b - a) * (analyticOrderNatAt riemannZeta (atHeight 0 b) : ℝ)) *
        (b - (a + b) / 2) :=
      mul_pos (mul_pos (sub_pos.mpr hab) hm) (by linarith)
    simpa [clearedTrap, hne, P, mul_re, mul_im] using hmul

/-- The cleared trap and a linear function with one interior zero have a quotient in the
principal slit plane along the entire boundary. This gives a single-valued boundary logarithm,
including at both former corner poles. -/
theorem zeta_trap_boundary_comparison (rh : RiemannHypothesis) (hh : XiHadamardLogDerivative)
    (hd : DigammaVerticalEstimate) {lam ε : ℝ} (hl : lam < 2 / Real.pi)
    (he : 0 < ε) (he' : ε < 2 - cStar lam) :
    ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, ConsecutiveCriticalZeros a b → normalizedGap a b ≤ lam →
      let w := (cStar (normalizedGap a b) + ε) / gapScale a
      ∃ r ∈ Ioo 0 w, ∀ u ∈ Icc 0 w, ∀ t ∈ Icc a b,
        u = 0 ∨ u = w ∨ t = a ∨ t = b →
        clearedTrap a b (atHeight u t) / (atHeight u t - atHeight r ((a + b) / 2)) ∈
          Complex.slitPlane := by
  filter_upwards [zeta_trap_boundary_signs rh hh hd hl he he'] with a hsign
  intro b hab hD w
  obtain ⟨hw, hleft, hright, hhorizontal⟩ := hsign b hab hD
  let r := min (w / 2) ((b - a) / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith [hab.2.1])
  have hrw : r < w := (min_le_left _ _).trans_lt (by linarith)
  have hrd : r ≤ b - a := (min_le_right _ _).trans (by linarith [hab.2.1])
  refine ⟨r, ⟨hr, hrw⟩, ?_⟩
  intro u hu t ht hedge
  have comparison (hregular : 0 < u ∨ t ∈ Ioo a b)
      (hsigns : 0 < (logDeriv riemannZeta (atHeight u t)).re *
        (comparisonRatio a b r (atHeight u t)).re) :
      clearedTrap a b (atHeight u t) / (atHeight u t - atHeight r ((a + b) / 2)) ∈
        Complex.slitPlane := by
    have hprod := pole_product_ne_zero hregular
    have hna : atHeight u t ≠ atHeight 0 a := by
      intro h
      simp [h] at hprod
    have hnb : atHeight u t ≠ atHeight 0 b := by
      intro h
      simp [h] at hprod
    have hq := same_halfPlane_quotient hsigns
    have heq : clearedTrap a b (atHeight u t) / (atHeight u t - atHeight r ((a + b) / 2)) =
        logDeriv riemannZeta (atHeight u t) / comparisonRatio a b r (atHeight u t) := by
      simp only [clearedTrap, ite_eq_right hna, ite_eq_right hnb, comparisonRatio,
        div_div_eq_mul_div]
      rw [mul_comm (logDeriv _ _)]
    rw [heq]
    exact hq
  rcases hedge with rfl | rfl | rfl | rfl
  · by_cases hcorner : t = a ∨ t = b
    · exact clearedTrap_corner_compare hab.1 hab.2.1 hab.2.2.1 hab.2.2.2.1 hcorner
    · have hna : t ≠ a := fun h ↦ hcorner (Or.inl h)
      have hnb : t ≠ b := fun h ↦ hcorner (Or.inr h)
      have ht' : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 hna.symm, lt_of_le_of_ne ht.2 hnb⟩
      exact comparison (Or.inr ht')
        (mul_pos_of_neg_of_neg (hleft t ht') (comparisonRatio_left hr ht'))
  · exact comparison (Or.inl hw) (mul_pos (hright t ht) (comparisonRatio_right hr hrw ht))
  · rcases ne_or_eq u 0 with hun | rfl
    · have hup := lt_of_le_of_ne hu.1 hun.symm
      exact comparison (Or.inl hup) (mul_pos (hhorizontal u ⟨hup, hu.2⟩).1
        (comparisonRatio_horizontal hab.2.1 hr hrd hup (Or.inl rfl)))
    · exact clearedTrap_corner_compare hab.1 hab.2.1 hab.2.2.1 hab.2.2.2.1 (Or.inl rfl)
  · rcases ne_or_eq u 0 with hun | rfl
    · have hup := lt_of_le_of_ne hu.1 hun.symm
      exact comparison (Or.inl hup) (mul_pos (hhorizontal u ⟨hup, hu.2⟩).2
        (comparisonRatio_horizontal hab.2.1 hr hrd hup (Or.inr rfl)))
    · exact clearedTrap_corner_compare hab.1 hab.2.1 hab.2.2.1 hab.2.2.2.1 (Or.inr rfl)

/-- Counterclockwise integral around the rectangle with left edge on the critical line. -/
noncomputable def trapContourIntegral (a b w : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ u : ℝ in 0..w, f (atHeight u a)) -
    (∫ u : ℝ in 0..w, f (atHeight u b)) +
    (∫ t : ℝ in a..b, I * f (atHeight w t)) -
    (∫ t : ℝ in a..b, I * f (atHeight 0 t))

private theorem affine_edge_integral {f g : ℂ → ℂ} {X : ℝ → ℂ} {v₀ v₁ : ℝ} {d : ℂ}
    (hX : ∀ v, HasDerivAt X d v)
    (hF : ∀ v ∈ uIcc v₀ v₁, AnalyticAt ℂ f (X v))
    (hG : ∀ v ∈ uIcc v₀ v₁, AnalyticAt ℂ g (X v))
    (hslit : ∀ v ∈ uIcc v₀ v₁, f (X v) / g (X v) ∈ Complex.slitPlane) :
    (∫ v : ℝ in v₀..v₁, d * (logDeriv f (X v) - logDeriv g (X v))) =
      Complex.log (f (X v₁) / g (X v₁)) - Complex.log (f (X v₀) / g (X v₀)) := by
  have hNZ (v : ℝ) (hv : v ∈ uIcc v₀ v₁) :
      f (X v) ≠ 0 ∧ g (X v) ≠ 0 := by
    have hq : f (X v) / g (X v) ≠ 0 := by
      intro hz
      simpa [hz, Complex.mem_slitPlane_iff] using hslit v hv
    exact ⟨fun hz ↦ hq (by simp [hz]), fun hz ↦ hq (by simp [hz])⟩
  let F : ℝ → ℂ := fun v ↦ Complex.log (f (X v) / g (X v))
  change _ = F v₁ - F v₀
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
  · intro v hv
    have hg := (hG v hv).differentiableAt
    have hf := (hF v hv).differentiableAt
    have hquot : DifferentiableAt ℂ (fun z ↦ f z / g z) (X v) := hf.div hg (hNZ v hv).2
    have hD : HasDerivAt (fun z ↦ Complex.log (f z / g z))
        (logDeriv (fun z ↦ f z / g z) (X v)) (X v) := hquot.hasDerivAt.clog (hslit v hv)
    rw [logDeriv_fun_div _ (hNZ v hv).1 (hNZ v hv).2 hf hg] at hD
    simpa only [F, Function.comp_def, smul_eq_mul] using hD.scomp v (hX v)
  · apply ContinuousOn.intervalIntegrable
    intro v hv
    have hF' : AnalyticAt ℂ (logDeriv f) (X v) := (hF v hv).deriv.div (hF v hv) (hNZ v hv).1
    have hG' : AnalyticAt ℂ (logDeriv g) (X v) := (hG v hv).deriv.div (hG v hv) (hNZ v hv).2
    exact (((hF'.sub hG').continuousAt.comp (hX v).continuousAt).const_mul d).continuousWithinAt

/-- If the quotient lies in one slit plane along the boundary, the difference of the
two logarithmic derivatives has contour integral zero. Only the boundary uses the logarithm. -/
theorem trapContourIntegral_logDeriv_sub {a b w : ℝ} (hab : a ≤ b) (hw : 0 ≤ w) {f g : ℂ → ℂ}
    (hF : ∀ u ∈ Icc 0 w, ∀ t ∈ Icc a b, AnalyticAt ℂ f (atHeight u t))
    (hG : ∀ u ∈ Icc 0 w, ∀ t ∈ Icc a b, AnalyticAt ℂ g (atHeight u t))
    (hslit : ∀ u ∈ Icc 0 w, ∀ t ∈ Icc a b, u = 0 ∨ u = w ∨ t = a ∨ t = b →
      f (atHeight u t) / g (atHeight u t) ∈ Complex.slitPlane) :
    trapContourIntegral a b w (fun s ↦ logDeriv f s - logDeriv g s) = 0 := by
  have hhor (t u : ℝ) : HasDerivAt (fun v : ℝ ↦ atHeight v t) (1 : ℂ) u := by
    simpa [atHeight] using
      (((hasDerivAt_id' u).const_add (1 / 2 : ℝ)).ofReal_comp.add_const ((t : ℂ) * I))
  have hvert (u t : ℝ) : HasDerivAt (fun v : ℝ ↦ atHeight u v) I t := by
    simpa [atHeight] using
      ((hasDerivAt_id' t).ofReal_comp.mul_const I).const_add ((1 / 2 + u : ℝ) : ℂ)
  let P := fun u t ↦ Complex.log (f (atHeight u t) / g (atHeight u t))
  have hor (t : ℝ) (ht : t ∈ Icc a b) (h : t = a ∨ t = b) :
      (∫ u : ℝ in 0..w, logDeriv f (atHeight u t) - logDeriv g (atHeight u t)) = P w t - P 0 t := by
    have hmem (u : ℝ) (hu : u ∈ uIcc 0 w) : u ∈ Icc 0 w := (uIcc_of_le hw) ▸ hu
    simpa [P] using affine_edge_integral (d := 1) (hhor t)
      (fun u hu ↦ hF u (hmem u hu) t ht) (fun u hu ↦ hG u (hmem u hu) t ht)
      (fun u hu ↦ hslit u (hmem u hu) t ht (Or.inr (Or.inr h)))
  have vert (u : ℝ) (hu : u ∈ Icc 0 w) (h : u = 0 ∨ u = w) :
      (∫ t : ℝ in a..b, I * (logDeriv f (atHeight u t) - logDeriv g (atHeight u t))) =
        P u b - P u a := by
    have hmem (t : ℝ) (ht : t ∈ uIcc a b) : t ∈ Icc a b := (uIcc_of_le hab) ▸ ht
    exact affine_edge_integral (hvert u)
      (fun t ht ↦ hF u hu t (hmem t ht)) (fun t ht ↦ hG u hu t (hmem t ht))
      (fun t ht ↦ hslit u hu t (hmem t ht) (h.elim Or.inl (Or.inr ∘ Or.inl)))
  unfold trapContourIntegral
  rw [hor a ⟨le_rfl, hab⟩ (Or.inl rfl), hor b ⟨hab, le_rfl⟩ (Or.inr rfl),
    vert w ⟨hw, le_rfl⟩ (Or.inr rfl), vert 0 ⟨le_rfl, hw⟩ (Or.inl rfl)]
  ring

/-- The cleared ζ′/ζ trap has the same boundary logarithmic-derivative integral as
a linear function whose unique zero lies strictly inside the trap. -/
theorem zeta_trap_contour_comparison (rh : RiemannHypothesis) (hh : XiHadamardLogDerivative)
    (hd : DigammaVerticalEstimate) {lam ε : ℝ} (hl : lam < 2 / Real.pi)
    (he : 0 < ε) (he' : ε < 2 - cStar lam) :
    ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, ConsecutiveCriticalZeros a b → normalizedGap a b ≤ lam →
      let w := (cStar (normalizedGap a b) + ε) / gapScale a
      ∃ r ∈ Ioo 0 w,
        trapContourIntegral a b w
          (fun s ↦ logDeriv (clearedTrap a b) s -
            logDeriv (fun z ↦ z - atHeight r ((a + b) / 2)) s) = 0 := by
  filter_upwards [zeta_trap_boundary_comparison rh hh hd hl he he'] with a ha
  intro b hab hD w
  obtain ⟨r, hr, hslit⟩ := ha b hab hD
  exact ⟨r, hr, trapContourIntegral_logDeriv_sub hab.2.1.le (hr.1.trans hr.2).le
    (zeta_trap_clear_corners rh hab).1 (fun _ _ _ _ ↦ analyticAt_id.fun_sub analyticAt_const) hslit⟩

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.derivative_order_at_zeta_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.derivative_order_at_zeta_zero

/-- info: 'ZetaPrimeTrap.zeta_trap_contour_comparison' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.zeta_trap_contour_comparison
