module

public import LegendreConjecture.TrapArgument
public import LegendreConjecture.XiExpansion
public import LegendreConjecture.DigammaLimit
import LegendreConjecture.ZetaHalfPlane
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rectangular zero count for the small-gap trap for the derivative of ζ. -/

@[expose] public section

namespace ZetaPrimeTrap

open Complex Filter Set
open scoped Topology

private theorem trapContourIntegral_sub {a b w : ℝ} (hab : a ≤ b) (hw : 0 ≤ w)
    {f g : ℂ → ℂ}
    (h : ∀ u ∈ Icc 0 w, ∀ t ∈ Icc a b, u = 0 ∨ u = w ∨ t = a ∨ t = b →
      ContinuousAt f (atHeight u t) ∧ ContinuousAt g (atHeight u t)) :
    trapContourIntegral a b w (fun z ↦ f z - g z) =
      trapContourIntegral a b w f - trapContourIntegral a b w g := by
  have edge (X : ℝ → ℂ) (hX : Continuous X) (v₀ v₁ : ℝ) (d : ℂ)
      (hc : ∀ v ∈ uIcc v₀ v₁, ContinuousAt f (X v) ∧ ContinuousAt g (X v)) :
      (∫ v in v₀..v₁, d * (f (X v) - g (X v))) =
        (∫ v in v₀..v₁, d * f (X v)) - (∫ v in v₀..v₁, d * g (X v)) := by
    simp only [mul_sub]
    apply intervalIntegral.integral_sub <;> apply ContinuousOn.intervalIntegrable
    · exact fun v hv ↦ (((hc v hv).1.comp hX.continuousAt).const_mul d).continuousWithinAt
    · exact fun v hv ↦ (((hc v hv).2.comp hX.continuousAt).const_mul d).continuousWithinAt
  have hor (t : ℝ) (ht : t ∈ Icc a b) (ht' : t = a ∨ t = b) :=
    edge (fun u ↦ atHeight u t) (by unfold atHeight; fun_prop) 0 w 1
      (fun u hu ↦ h u ((uIcc_of_le hw) ▸ hu) t ht (Or.inr (Or.inr ht')))
  have vert (u : ℝ) (hu : u ∈ Icc 0 w) (hu' : u = 0 ∨ u = w) :=
    edge (atHeight u) (by unfold atHeight; fun_prop) a b I
      (fun t ht ↦ h u hu t ((uIcc_of_le hab) ▸ ht) (hu'.elim Or.inl (Or.inr ∘ Or.inl)))
  simp only [one_mul] at hor
  unfold trapContourIntegral
  rw [hor a ⟨le_rfl, hab⟩ (Or.inl rfl), hor b ⟨hab, le_rfl⟩ (Or.inr rfl),
    vert w ⟨hw, le_rfl⟩ (Or.inr rfl), vert 0 ⟨le_rfl, hw⟩ (Or.inl rfl)]
  ring

private theorem clearedTrap_order (rh : RiemannHypothesis) {a b u t : ℝ}
    (hu : 0 < u) (ht : 0 < t) :
    analyticOrderNatAt (clearedTrap a b) (atHeight u t) =
      analyticOrderNatAt (deriv riemannZeta) (atHeight u t) := by
  let s := atHeight u t
  have hs : s ≠ 1 := by
    intro hs
    have h := congrArg Complex.im hs
    simp [s, ht.ne'] at h
  have hcorner (r : ℝ) : s ≠ atHeight 0 r := by
    intro hs
    have h := congrArg Complex.re hs
    simp only [s, atHeight_re, add_right_inj] at h
    exact hu.ne' h
  have hz : riemannZeta s ≠ 0 :=
    LegendreConjecture.zetaZeroFree_of_riemannHypothesis rh s (by simp [s, hu])
  have ha : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs)
  let g (z : ℂ) := (z - atHeight 0 a) * (z - atHeight 0 b) / riemannZeta z
  have hg : AnalyticAt ℂ g s :=
    ((analyticAt_id.fun_sub analyticAt_const).fun_mul
      (analyticAt_id.fun_sub analyticAt_const)).div ha hz
  have hg₀ : g s ≠ 0 :=
    div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hcorner a)) (sub_ne_zero.mpr (hcorner b))) hz
  have heq : clearedTrap a b =ᶠ[𝓝 s] fun z ↦ g z * deriv riemannZeta z := by
    filter_upwards [eventually_ne_nhds (hcorner a), eventually_ne_nhds (hcorner b)] with z hza hzb
    simp [clearedTrap, hza, hzb, g, logDeriv_apply, div_eq_mul_inv, mul_assoc, mul_comm]
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr heq, analyticOrderAt_fun_mul hg ha.deriv,
    hg.analyticOrderAt_eq_zero.mpr hg₀, zero_add]

/-- Under RH, every sufficiently high consecutive pair of distinct positive critical-line
zeros with normalized gap bounded by `lam` traps exactly one zero of ζ′. The trapped
zero is simple, and the width is `(cStar (normalizedGap a b) + ε) / gapScale a`. -/
theorem zeta_trap_unique_zero (rh : RiemannHypothesis) {lam ε : ℝ}
    (hl : lam < 2 / Real.pi) (he : 0 < ε) (he' : ε < 2 - cStar lam) :
    ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, ConsecutiveCriticalZeros a b → normalizedGap a b ≤ lam →
      let w := (cStar (normalizedGap a b) + ε) / gapScale a
      let isInteriorZero := fun z : ℂ ↦
        (∃ u ∈ Ioo 0 w, ∃ t ∈ Ioo a b, z = atHeight u t) ∧ deriv riemannZeta z = 0
      (∃! z, isInteriorZero z) ∧
        ∀ z, isInteriorZero z → analyticOrderNatAt (deriv riemannZeta) z = 1 := by
  classical
  filter_upwards [zeta_trap_boundary_comparison rh (xi_hadamard_of_rh rh)
    digamma_vertical_estimate hl he he'] with a hboundary
  intro b hab hD w isInteriorZero
  obtain ⟨r, hr, hslit⟩ := hboundary b hab hD
  have hab' := hab.2.1
  have hw := hr.1.trans hr.2
  let f := clearedTrap a b
  let p := atHeight r ((a + b) / 2)
  let g : ℂ → ℂ := fun z ↦ z - p
  have hclear := zeta_trap_clear_corners (w := w) rh hab
  have hg (z : ℂ) : AnalyticAt ℂ g z := analyticAt_id.fun_sub analyticAt_const
  have hne (u : ℝ) (hu : u ∈ Icc 0 w) (t : ℝ) (ht : t ∈ Icc a b)
      (hedge : u = 0 ∨ u = w ∨ t = a ∨ t = b) :
      f (atHeight u t) ≠ 0 ∧ g (atHeight u t) ≠ 0 := by
    have hq : f (atHeight u t) / g (atHeight u t) ≠ 0 :=
      slitPlane_ne_zero (hslit u hu t ht hedge)
    exact ⟨fun h ↦ hq (by simp [h]), fun h ↦ hq (by simp [h])⟩
  have hdiff := trapContourIntegral_logDeriv_sub hab'.le hw.le hclear.1
    (fun u _ t _ ↦ hg (atHeight u t)) hslit
  have hlinear := trapContourIntegral_sub hab'.le hw.le
    (f := logDeriv f) (g := logDeriv g) (fun u hu t ht hedge ↦ by
      have hf := hclear.1 u hu t ht
      obtain ⟨hnf, hng⟩ := hne u hu t ht hedge
      exact ⟨(hf.deriv.div hf hnf).continuousAt,
        ((hg _).deriv.div (hg _) hng).continuousAt⟩)
  rw [hlinear] at hdiff
  have hlog : logDeriv g = fun z ↦ (z - p)⁻¹ := by
    funext z
    have hd : HasDerivAt g 1 z := (hasDerivAt_id' z).sub_const p
    rw [logDeriv_apply, hd.deriv, one_div]
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hpole : trapContourIntegral a b w (logDeriv g) = 2 * (Real.pi : ℂ) * I := by
    rw [hlog]
    exact trapContourIntegral_pole hr hmid
  obtain ⟨S, hS, hpositive, hcount⟩ := trap_argument_principle hab' hw hclear.1
    (fun u hu t ht hedge ↦ (hne u hu t ht hedge).1)
  have hperiod : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hsumℂ : (∑ z ∈ S, (analyticOrderNatAt f z : ℂ)) = 1 := by
    apply mul_right_injective₀ hperiod
    change 2 * (Real.pi : ℂ) * I * _ = 2 * (Real.pi : ℂ) * I * 1
    rw [mul_one, ← hcount, ← hpole]
    exact sub_eq_zero.mp hdiff
  have hsum : (∑ z ∈ S, analyticOrderNatAt f z) = 1 := by exact_mod_cast hsumℂ
  have hcard : S.card = 1 := by
    apply le_antisymm
    · calc
        S.card = ∑ _z ∈ S, (1 : ℕ) := by simp
        _ ≤ ∑ z ∈ S, analyticOrderNatAt f z := Finset.sum_le_sum hpositive
        _ = 1 := hsum
    · rw [Finset.one_le_card]
      by_contra h
      have hS₀ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [hS₀] at hsum
  have hmem (z : ℂ) : z ∈ S ↔ isInteriorZero z := by
    rw [hS]
    constructor
    · rintro ⟨⟨u, hu, t, ht, rfl⟩, hz⟩
      exact ⟨⟨u, hu, t, ht, rfl⟩, (hclear.2.2.2 u ⟨hu.1, hu.2.le⟩ t ht).mp hz⟩
    · rintro ⟨⟨u, hu, t, ht, rfl⟩, hz⟩
      exact ⟨⟨u, hu, t, ht, rfl⟩, (hclear.2.2.2 u ⟨hu.1, hu.2.le⟩ t ht).mpr hz⟩
  obtain ⟨z, hzS⟩ := Finset.card_eq_one.mp hcard
  have hsingleton (z' : ℂ) : isInteriorZero z' ↔ z' = z := by
    rw [← hmem, hzS, Finset.mem_singleton]
  refine ⟨⟨z, (hsingleton z).mpr rfl, fun z' hz' ↦ (hsingleton z').mp hz'⟩, ?_⟩
  intro z' hz'
  have hm : analyticOrderNatAt f z' = 1 := by
    simpa [hzS, (hsingleton z').mp hz'] using hsum
  obtain ⟨⟨u, hu, t, ht, rfl⟩, _⟩ := hz'
  exact (clearedTrap_order rh hu.1 (hab.1.trans ht.1)).symm.trans hm

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.zeta_trap_unique_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.zeta_trap_unique_zero
