module

public import LegendreConjecture.TrapMultiplicity
public import LegendreConjecture.TrapTransfer
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A dyadic lower bound for the number of ζ′ zeros near the critical line. -/

@[expose] public section

namespace ZetaPrimeTrap

open Complex Filter Set
open scoped Topology

private theorem exists_trap_threshold {c : ℝ} (hc : cStar (1 / 2) < c) :
    ∃ lam : ℝ, 1 / 2 < lam ∧ lam < 2 / Real.pi ∧ cStar lam < min c 2 := by
  have hcont : Continuous cStar := by unfold cStar; fun_prop
  have h : ∀ᶠ d : ℝ in 𝓝 (1 / 2 : ℝ), cStar d < min c 2 :=
    hcont.continuousAt.eventually_lt continuousAt_const
      (lt_min hc (cStar_lt_two (by norm_num) dpc_delta_lt_two_div_pi))
  obtain ⟨l, u, hhalf, hsub⟩ := h.exists_Ioo_subset
  obtain ⟨lam, hlow, hu⟩ := exists_between (lt_min dpc_delta_lt_two_div_pi hhalf.2)
  exact ⟨lam, hlow, hu.trans_le (min_le_left _ _),
    hsub ⟨hhalf.1.trans hlow, hu.trans_le (min_le_right _ _)⟩⟩

private theorem eventually_trap_width_lt {lam ε c : ℝ} (hε : 0 < ε)
    (hc : cStar lam + ε < c) :
    ∀ᶠ T : ℝ in atTop, ∀ a b : ℝ, T ≤ a → a ≤ b → normalizedGap a b ≤ lam →
      (cStar (normalizedGap a b) + ε) / gapScale a < c / Real.log (2 * T) := by
  let C := cStar lam + ε
  have hC : 0 < C := add_pos_of_nonneg_of_pos (cStar_nonneg _) hε
  have hdiff : 0 < c - C := sub_pos.mpr hc
  have hscale : Tendsto gapScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hscale.eventually_gt_atTop 0,
    hscale.eventually_gt_atTop (C * (Real.log 2 + Real.log (2 * Real.pi)) / (c - C))]
    with T hT hLT hmargin
  intro a b ha hab hgap
  have hT0 := zero_lt_one.trans hT
  have hπ : 0 < 2 * Real.pi := by positivity
  have hLa : gapScale T ≤ gapScale a :=
    Real.log_le_log (div_pos hT0 hπ) (div_le_div_of_nonneg_right ha hπ.le)
  have hgap0 : 0 ≤ normalizedGap a b :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (hLT.le.trans hLa)) hπ.le
  have hlog : 0 < Real.log (2 * T) := Real.log_pos (by linarith)
  have hlog_eq : Real.log (2 * T) = gapScale T + (Real.log 2 + Real.log (2 * Real.pi)) := by
    rw [gapScale, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hT0.ne',
      Real.log_div hT0.ne' hπ.ne']
    ring
  have hratio : C / gapScale T < c / Real.log (2 * T) := by
    rw [div_lt_div_iff₀ hLT hlog, hlog_eq]
    have hm := (div_lt_iff₀ hdiff).mp hmargin
    nlinarith only [hm]
  calc
    _ ≤ C / gapScale a := div_le_div_of_nonneg_right
      (add_le_add_left (cStar_mono hgap0 hgap) ε) (hLT.le.trans hLa)
    _ ≤ C / gapScale T := div_le_div_of_nonneg_left hC.le hLT hLa
    _ < _ := hratio

/-- Under RH and the DPC small-spacing bound, each sufficiently high dyadic window
contains at least `δ * X * log X` zeros of ζ′ within the indicated cutoff,
counted with their analytic multiplicities. -/
theorem zeta_prime_dyadic_density_of_dpc (rh : RiemannHypothesis) {γ : PositiveZeroOrdinates}
    (hdpc : DPCSmallSpacings γ) {c : ℝ} (hc : cStar (1 / 2) < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∃ S : Finset ℂ,
      (∀ p ∈ S, X / 2 ≤ p.im ∧ p.im ≤ X ∧ p.re ≤ 1 / 2 + c / Real.log X ∧
        deriv riemannZeta p = 0) ∧
      δ * X * Real.log X ≤ (↑(∑ p ∈ S, analyticOrderNatAt (deriv riemannZeta) p) : ℝ) := by
  classical
  obtain ⟨lam, hlam, hlamπ, hlamc⟩ := exists_trap_threshold hc
  let ε := (min c 2 - cStar lam) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hε₂ : ε < 2 - cStar lam := by dsimp [ε]; linarith [min_le_right c 2]
  have hεc : cStar lam + ε < c := by dsimp [ε]; linarith [min_le_left c 2]
  obtain ⟨A, htrap⟩ := eventually_atTop.mp (zeta_trap_unique_zero rh hlamπ hε hε₂)
  obtain ⟨δ, hδ, hspacings⟩ := hdpc.normalized hlam
  refine ⟨δ / 4, by positivity, ?_⟩
  have hhalf : Tendsto (fun X : ℝ ↦ X / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hhalf.eventually hspacings, hhalf.eventually (eventually_trap_width_lt hε hεc),
    hhalf.eventually_ge_atTop (max A 2)] with X hS hwidth hXlarge
  let T := X / 2
  have hX : 2 * T = X := by dsimp [T]; ring
  have hAT : A ≤ T := (le_max_left _ _).trans hXlarge
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hXlarge
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hc0 : 0 < c := (cStar_nonneg _).trans_lt hc
  obtain ⟨I, hcard, hi⟩ := hS
  have hselected (n : ℕ) (hn : n ∈ I) : ∃ p : ℂ,
      ((γ.ordinate n = γ.ordinate (n + 1) ∧ p = atHeight 0 (γ.ordinate n)) ∨
        (p.im ∈ Ioo (γ.ordinate n) (γ.ordinate (n + 1)) ∧ deriv riemannZeta p = 0 ∧
          analyticOrderNatAt (deriv riemannZeta) p = 1)) ∧
      p.im ∈ Icc T X ∧ p.re ≤ 1 / 2 + c / Real.log X := by
    obtain ⟨ha, hb, hgap⟩ := hi n hn
    rcases (γ.monotone_ordinate (Nat.le_succ n)).eq_or_lt with hrepeated | hstrict
    · refine ⟨atHeight 0 (γ.ordinate n), Or.inl ⟨hrepeated, rfl⟩, ?_, ?_⟩
      · rw [atHeight_im]
        exact ⟨ha, hrepeated.le.trans (hX ▸ hb)⟩
      · simpa using le_add_of_nonneg_right (a := (1 / 2 : ℝ)) (div_nonneg hc0.le hlogX.le)
    · obtain ⟨⟨p, hp, _⟩, horder⟩ := htrap _ (hAT.trans ha) _
        (consecutiveCriticalZeros_of_ordinates γ hstrict) hgap.le
      have hpOrder := horder p hp
      obtain ⟨⟨u, hu, t, ht, rfl⟩, hz⟩ := hp
      refine ⟨atHeight u t, Or.inr ⟨by simpa using ht, hz, hpOrder⟩, ?_, ?_⟩
      · rw [atHeight_im]
        exact ⟨ha.trans ht.1.le, ht.2.le.trans (hX ▸ hb)⟩
      · rw [atHeight_re]
        have hw := hwidth _ _ ha hstrict.le hgap.le
        exact add_le_add_right (hu.2.trans (hX ▸ hw)).le _
  choose! z hz using hselected
  obtain ⟨hzeros, hcount⟩ := trap_image_count γ I z (fun n hn ↦ (hz n hn).1)
  refine ⟨I.image z, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hz n hn).2.1.1, (hz n hn).2.1.2, (hz n hn).2.2, hzeros _ hp⟩
  have hlog_le : Real.log X ≤ 2 * Real.log T := by
    rw [← hX, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hT0.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT2]
  calc
    δ / 4 * X * Real.log X ≤ δ / 4 * X * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = δ * T * Real.log T := by rw [← hX]; ring
    _ ≤ (I.card : ℝ) := hcard
    _ ≤ _ := by exact_mod_cast hcount

/-- The rational cutoff `0.76202` lies strictly above the limiting DPC cutoff. -/
theorem zeta_prime_dyadic_density_dpc_cutoff (rh : RiemannHypothesis)
    {γ : PositiveZeroOrdinates} (hdpc : DPCSmallSpacings γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∃ S : Finset ℂ,
      (∀ p ∈ S, X / 2 ≤ p.im ∧ p.im ≤ X ∧
        p.re ≤ 1 / 2 + (76202 / 100000 : ℝ) / Real.log X ∧ deriv riemannZeta p = 0) ∧
      δ * X * Real.log X ≤ (↑(∑ p ∈ S, analyticOrderNatAt (deriv riemannZeta) p) : ℝ) :=
  zeta_prime_dyadic_density_of_dpc rh hdpc dpc_cutoff_lt

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.zeta_prime_dyadic_density_of_dpc' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.zeta_prime_dyadic_density_of_dpc

/-- info: 'ZetaPrimeTrap.zeta_prime_dyadic_density_dpc_cutoff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.zeta_prime_dyadic_density_dpc_cutoff
