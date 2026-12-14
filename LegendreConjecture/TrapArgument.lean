module

public import LegendreConjecture.TrapPole
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The argument principle for a rectangle whose left edge is on the critical line. -/

@[expose] public section

namespace ZetaPrimeTrap

open Complex Filter Set
open scoped Topology

private noncomputable abbrev trapRect (a b w : ℝ) : Set ℂ :=
  Rectangle (atHeight 0 a) (atHeight w b)

private def trapEdge (a b w : ℝ) : Set ℂ :=
  {z | ∃ u ∈ Icc 0 w, ∃ t ∈ Icc a b, z = atHeight u t ∧
    (u = 0 ∨ u = w ∨ t = a ∨ t = b)}

private theorem atHeight_coords (z : ℂ) : atHeight (z.re - 1 / 2) z.im = z := by
  apply Complex.ext
  · rw [atHeight_re]
    ring
  · exact atHeight_im _ _

private theorem mem_trapRect {a b w : ℝ} (hab : a ≤ b) (hw : 0 ≤ w) {z : ℂ} :
    z ∈ trapRect a b w ↔ z.re - 1 / 2 ∈ Icc 0 w ∧ z.im ∈ Icc a b := by
  simp only [trapRect, Rectangle, mem_reProdIm, atHeight_re, atHeight_im, add_zero,
    uIcc_of_le hab, uIcc_of_le (le_add_of_nonneg_right hw), mem_Icc]
  constructor <;> rintro ⟨⟨hl, hr⟩, ht⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ht⟩

private theorem atHeight_mem_trapRect {a b w u t : ℝ} (hab : a ≤ b) (hw : 0 ≤ w)
    (hu : u ∈ Icc 0 w) (ht : t ∈ Icc a b) : atHeight u t ∈ trapRect a b w := by
  rw [mem_trapRect hab hw]
  simpa only [atHeight_re, atHeight_im, add_sub_cancel_left] using And.intro hu ht

private theorem trapContourIntegral_eq_zero {a b w : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (trapRect a b w)) : trapContourIntegral a b w f = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (atHeight 0 a) (atHeight w b) hf
  have hhor (t : ℝ) :
      (∫ u in (0 : ℝ)..w, f (atHeight u t)) =
        ∫ x in (1 / 2 : ℝ)..1 / 2 + w, f (x + (t : ℂ) * I) := by
    simpa only [atHeight, add_zero] using
      intervalIntegral.integral_comp_add_left (a := 0) (b := w)
        (fun x : ℝ ↦ f (x + (t : ℂ) * I)) (1 / 2)
  rw [trapContourIntegral, hhor a, hhor b, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [atHeight_re, atHeight_im, add_zero, smul_eq_mul] at h
  simpa only [atHeight, add_zero] using h

private theorem trapContourIntegral_add_on_edge {a b w : ℝ} (hab : a ≤ b) (hw : 0 ≤ w)
    {F f g : ℂ → ℂ} (c : ℂ) (he : EqOn F (fun z ↦ f z + c * g z) (trapEdge a b w))
    (hf : ContinuousOn f (trapEdge a b w)) (hg : ContinuousOn g (trapEdge a b w)) :
    trapContourIntegral a b w F =
      trapContourIntegral a b w f + c * trapContourIntegral a b w g := by
  have edge {s t : ℝ} {X : ℝ → ℂ} (hX : Continuous X)
      (h : MapsTo X (uIcc s t) (trapEdge a b w)) (d : ℂ) :
      (∫ x in s..t, d * F (X x)) =
        (∫ x in s..t, d * f (X x)) + c * (∫ x in s..t, d * g (X x)) := by
    have hfi : IntervalIntegrable (fun x ↦ d * f (X x)) MeasureTheory.volume s t :=
      ((hf.comp hX.continuousOn h).const_mul d).intervalIntegrable
    have hgi : IntervalIntegrable (fun x ↦ d * g (X x)) MeasureTheory.volume s t :=
      ((hg.comp hX.continuousOn h).const_mul d).intervalIntegrable
    calc
      (∫ x in s..t, d * F (X x)) =
          ∫ x in s..t, (d * f (X x) + c * (d * g (X x))) := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [he (h hx)]
        dsimp
        ring
      _ = _ := by rw [intervalIntegral.integral_add hfi (hgi.const_mul c),
          intervalIntegral.integral_const_mul c]
  have hor (t : ℝ) (ht : t ∈ Icc a b) (hs : t = a ∨ t = b) :
      (∫ u in (0 : ℝ)..w, F (atHeight u t)) =
        (∫ u in (0 : ℝ)..w, f (atHeight u t)) + c * (∫ u in (0 : ℝ)..w, g (atHeight u t)) := by
    simpa only [one_mul] using edge (X := fun u ↦ atHeight u t)
      (by unfold atHeight; fun_prop)
      (by
        rw [uIcc_of_le hw]
        exact fun u hu ↦ ⟨u, hu, t, ht, rfl, Or.inr (Or.inr hs)⟩) 1
  have vert (u : ℝ) (hu : u ∈ Icc 0 w) (hs : u = 0 ∨ u = w) :
      (∫ t in a..b, I * F (atHeight u t)) =
        (∫ t in a..b, I * f (atHeight u t)) + c * (∫ t in a..b, I * g (atHeight u t)) := by
    exact edge (X := atHeight u) (by unfold atHeight; fun_prop)
      (by
        rw [uIcc_of_le hab]
        exact fun t ht ↦ ⟨u, hu, t, ht, rfl, hs.elim Or.inl (Or.inr ∘ Or.inl)⟩) I
  rw [trapContourIntegral, hor a ⟨le_rfl, hab⟩ (Or.inl rfl), hor b ⟨hab, le_rfl⟩ (Or.inr rfl),
    vert w ⟨hw, le_rfl⟩ (Or.inr rfl), vert 0 ⟨le_rfl, hw⟩ (Or.inl rfl)]
  unfold trapContourIntegral
  ring

private theorem strip_trap_zero {R : Set ℂ} {f : ℂ → ℂ} {p : ℂ} (hp : p ∈ R)
    (hf : AnalyticOnNhd ℂ f R) (hfin : analyticOrderAt f p ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g R ∧ g p ≠ 0 ∧
      f = (fun z ↦ (z - p) ^ analyticOrderNatAt f p * g z) ∧
      (∀ z ∈ R, z ≠ p → analyticOrderAt f z = analyticOrderAt g z) := by
  classical
  let n := analyticOrderNatAt f p
  obtain ⟨q, hq, hnq, he⟩ := (hf p hp).analyticOrderAt_ne_top.mp hfin
  let g : ℂ → ℂ := fun z ↦ if z = p then q p else f z / (z - p) ^ n
  have hpow (z : ℂ) : AnalyticAt ℂ (fun y : ℂ ↦ (y - p) ^ n) z :=
    (analyticAt_id.fun_sub analyticAt_const).pow n
  have hnp (z : ℂ) (hz : z ≠ p) : (z - p) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  have hg : AnalyticOnNhd ℂ g R := by
    intro z hz
    by_cases hzp : z = p
    · subst z
      refine hq.congr ?_
      filter_upwards [he] with y hy
      by_cases hyp : y = p
      · simp [g, hyp]
      · change f y = (y - p) ^ n • q y at hy
        simp only [g, ite_eq_right hyp, hy, smul_eq_mul, mul_comm ((y - p) ^ n) (q y),
          mul_div_cancel_right₀ _ (hnp y hyp)]
    · refine ((hf z hz).div (hpow z) (hnp z hzp)).congr ?_
      filter_upwards [eventually_ne_nhds hzp] with y hy using by simp [g, hy]
  have hfg : f = (fun z ↦ (z - p) ^ n * g z) := by
    funext z
    by_cases hz : z = p
    · subst z
      simpa [g, smul_eq_mul, n] using he.eq_of_nhds
    · rw [show g z = f z / (z - p) ^ n by simp [g, hz], mul_div_cancel₀ _ (hnp z hz)]
  refine ⟨g, hg, by simpa [g] using hnq, hfg, ?_⟩
  intro z hz hzp
  calc
    analyticOrderAt f z = analyticOrderAt (fun y ↦ (y - p) ^ n * g y) z :=
      congrArg (fun F ↦ analyticOrderAt F z) hfg
    _ = analyticOrderAt g z := by
      rw [analyticOrderAt_fun_mul (hpow z) (hg z hz),
        (hpow z).analyticOrderAt_eq_zero.mpr (hnp z hzp), zero_add]

private theorem trap_argument_count {a b w : ℝ} (hab : a ≤ b) (hw : 0 ≤ w)
    (S : Finset ℂ) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (trapRect a b w))
    (hfin : ∀ z ∈ trapRect a b w, analyticOrderAt f z ≠ ⊤)
    (hS : ∀ z, z ∈ S ↔ z ∈ trapRect a b w ∧ f z = 0)
    (hI : ∀ p ∈ S, ∃ u ∈ Ioo 0 w, ∃ t ∈ Ioo a b, p = atHeight u t) :
    trapContourIntegral a b w (logDeriv f) =
      2 * (Real.pi : ℂ) * I * (∑ z ∈ S, (analyticOrderNatAt f z : ℂ)) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.sum_empty, mul_zero]
    refine trapContourIntegral_eq_zero (fun z hz ↦ ?_)
    have hnz : f z ≠ 0 := fun hz₀ ↦ Finset.notMem_empty z ((hS z).mpr ⟨hz, hz₀⟩)
    exact ((hf z hz).deriv.div (hf z hz) hnz).differentiableAt.differentiableWithinAt
  | @insert p S hp IH =>
    have hpS := Finset.mem_insert_self p S
    have hpR := ((hS p).mp hpS).1
    obtain ⟨r, hr, t, ht, hpt⟩ := hI p hpS
    obtain ⟨g, hg, hgp, hfg, hord⟩ := strip_trap_zero hpR hf (hfin p hpR)
    let n := analyticOrderNatAt f p
    have hpow (z : ℂ) : AnalyticAt ℂ (fun y : ℂ ↦ (y - p) ^ n) z :=
      (analyticAt_id.fun_sub analyticAt_const).pow n
    have hzorder (z : ℂ) (hz : z ∈ S) :
        (analyticOrderNatAt g z : ℂ) = (analyticOrderNatAt f z : ℂ) := by
      have hz' := (hS z).mp (Finset.mem_insert_of_mem hz)
      exact congrArg (fun m : ℕ∞ ↦ (m.toNat : ℂ))
        (hord z hz'.1 (ne_of_mem_of_not_mem hz hp)).symm
    have hSg (z : ℂ) : z ∈ S ↔ z ∈ trapRect a b w ∧ g z = 0 := by
      constructor
      · intro hz
        have hz' := (hS z).mp (Finset.mem_insert_of_mem hz)
        refine ⟨hz'.1, ?_⟩
        have hzp : z ≠ p := ne_of_mem_of_not_mem hz hp
        have hzfg := (congrFun hfg z).symm.trans hz'.2
        exact (mul_eq_zero.mp hzfg).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hzp))
      · rintro ⟨hz, hz₀⟩
        refine (Finset.mem_insert.mp ((hS z).mpr ⟨hz, ?_⟩)).resolve_left ?_
        · exact (congrFun hfg z).trans (by simp [hz₀])
        · rintro rfl
          exact hgp hz₀
    have hfgfin (z : ℂ) (hz : z ∈ trapRect a b w) : analyticOrderAt g z ≠ ⊤ := by
      by_cases hzp : z = p
      · subst z
        simp [(hg p hz).analyticOrderAt_eq_zero.mpr hgp]
      · rw [← hord z hz hzp]
        exact hfin z hz
    have hcount := IH hg hfgfin hSg (fun z hz ↦ hI z (Finset.mem_insert_of_mem hz))
    have hedges (z : ℂ) (hz : z ∈ trapEdge a b w) : z ∈ trapRect a b w ∧ z ≠ p ∧ g z ≠ 0 := by
      rcases hz with ⟨u, hu, v, hv, rfl, hs⟩
      have hR := atHeight_mem_trapRect hab hw hu hv
      have haway (q : ℂ) (hq : q ∈ insert p S) : atHeight u v ≠ q := by
        obtain ⟨x, hx, y, hy, rfl⟩ := hI q hq
        intro he
        have hu' : u = x := by simpa using congrArg Complex.re he
        have hv' : v = y := by simpa using congrArg Complex.im he
        rcases hs with h | h | h | h <;> linarith [hx.1, hx.2, hy.1, hy.2]
      exact ⟨hR, haway p hpS, fun hzero ↦
        haway _ (Finset.mem_insert_of_mem ((hSg _).mpr ⟨hR, hzero⟩)) rfl⟩
    have hlog (z : ℂ) (hz : z ∈ trapEdge a b w) :
        logDeriv f z = logDeriv g z + (n : ℂ) * (z - p)⁻¹ := by
      obtain ⟨hR, hzp, hgz⟩ := hedges z hz
      have hl : DifferentiableAt ℂ (fun y : ℂ ↦ y - p) z := by fun_prop
      calc
        logDeriv f z = logDeriv (fun y ↦ (y - p) ^ n * g y) z :=
          congrArg (fun F ↦ logDeriv F z) hfg
        _ = _ := by
          have hlin : logDeriv (fun y : ℂ ↦ y - p) z = (z - p)⁻¹ := by
            rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
          rw [logDeriv_fun_mul (f := fun y : ℂ ↦ (y - p) ^ n) z
            (pow_ne_zero _ (sub_ne_zero.mpr hzp)) hgz
            (hpow z).differentiableAt (hg z hR).differentiableAt,
            logDeriv_fun_pow hl, hlin, add_comm]
    have hga : AnalyticOnNhd ℂ (logDeriv g) (trapEdge a b w) := by
      intro z hz
      obtain ⟨hR, _, hgz⟩ := hedges z hz
      exact (hg z hR).deriv.div (hg z hR) hgz
    have hsplit := trapContourIntegral_add_on_edge hab hw (f := logDeriv g)
      (g := fun z ↦ (z - p)⁻¹) (n : ℂ) (fun z hz ↦ hlog z hz)
      hga.continuousOn
      (fun z hz ↦ ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr (hedges z hz).2.1)).continuousWithinAt)
    have hpole : trapContourIntegral a b w (fun z ↦ (z - p)⁻¹) = 2 * (Real.pi : ℂ) * I := by
      rw [hpt]
      exact trapContourIntegral_pole hr ht
    rw [hsplit, hcount, hpole, Finset.sum_insert hp, Finset.sum_congr rfl hzorder]
    dsimp only [n]
    ring

/-- The rectangular contour integral of the logarithmic derivative counts the interior zeros
with analytic multiplicity when the function is analytic across the closed rectangle and
nonvanishing on its boundary. -/
theorem trap_argument_principle {a b w : ℝ} (hab : a < b) (hw : 0 < w) {f : ℂ → ℂ}
    (hf : ∀ u ∈ Icc 0 w, ∀ t ∈ Icc a b, AnalyticAt ℂ f (atHeight u t))
    (hne : ∀ u ∈ Icc 0 w, ∀ t ∈ Icc a b, u = 0 ∨ u = w ∨ t = a ∨ t = b → f (atHeight u t) ≠ 0) :
    ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ (∃ u ∈ Ioo 0 w, ∃ t ∈ Ioo a b, z = atHeight u t) ∧ f z = 0) ∧
      (∀ z ∈ S, 0 < analyticOrderNatAt f z) ∧
      trapContourIntegral a b w (logDeriv f) =
        2 * (Real.pi : ℂ) * I * (∑ z ∈ S, (analyticOrderNatAt f z : ℂ)) := by
  classical
  have hfa : AnalyticOnNhd ℂ f (trapRect a b w) := by
    intro z hz
    obtain ⟨hu, ht⟩ := (mem_trapRect hab.le hw.le).mp hz
    simpa only [atHeight_coords] using hf _ hu _ ht
  have hc : IsCompact (trapRect a b w) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hconn : IsPreconnected (trapRect a b w) := by
    rw [trapRect, Complex.rectangle_eq_convexHull]
    exact (convex_convexHull ℝ _).isPreconnected
  have hcorner := atHeight_mem_trapRect hab.le hw.le ⟨le_rfl, hw.le⟩ ⟨le_rfl, hab.le⟩
  have hzero := hne 0 ⟨le_rfl, hw.le⟩ a ⟨le_rfl, hab.le⟩ (Or.inl rfl)
  have hfin (z : ℂ) (hz : z ∈ trapRect a b w) : analyticOrderAt f z ≠ ⊤ :=
    hfa.analyticOrderAt_ne_top_of_isPreconnected hconn hcorner hz
      (by simp [(hfa _ hcorner).analyticOrderAt_eq_zero.mpr hzero])
  let D := MeromorphicOn.divisor f (trapRect a b w)
  have hd := D.finiteSupport hc
  let S := hd.toFinset
  have hdval (z : ℂ) (hz : z ∈ trapRect a b w) : D z = (analyticOrderNatAt f z : ℤ) := by
    change MeromorphicOn.divisor f (trapRect a b w) z = _
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfa hz, ← Nat.cast_analyticOrderNatAt (hfin z hz)]
    rfl
  have hpos (z : ℂ) (hz : z ∈ trapRect a b w) : analyticOrderNatAt f z ≠ 0 ↔ f z = 0 := by
    simp [analyticOrderNatAt, (hfa z hz).analyticOrderAt_eq_zero, hfin z hz]
  have hS (z : ℂ) : z ∈ S ↔ z ∈ trapRect a b w ∧ f z = 0 := by
    rw [Set.Finite.mem_toFinset]
    change D z ≠ 0 ↔ _
    constructor
    · intro hz
      have hR := D.supportWithinDomain hz
      rw [hdval z hR, ne_eq, Int.natCast_eq_zero] at hz
      exact ⟨hR, (hpos z hR).mp hz⟩
    · rintro ⟨hz, hzero⟩
      rw [hdval z hz, ne_eq, Int.natCast_eq_zero]
      exact (hpos z hz).mpr hzero
  have hI (z : ℂ) (hz : z ∈ S) : ∃ u ∈ Ioo 0 w, ∃ t ∈ Ioo a b, z = atHeight u t := by
    obtain ⟨hR, hz₀⟩ := (hS z).mp hz
    obtain ⟨hu, ht⟩ := (mem_trapRect hab.le hw.le).mp hR
    have hedge : ¬ (z.re - 1 / 2 = 0 ∨ z.re - 1 / 2 = w ∨ z.im = a ∨ z.im = b) := by
      intro he
      exact hne _ hu _ ht he (by simpa only [atHeight_coords] using hz₀)
    push Not at hedge
    exact ⟨_, ⟨lt_of_le_of_ne hu.1 hedge.1.symm, lt_of_le_of_ne hu.2 hedge.2.1⟩,
      _, ⟨lt_of_le_of_ne ht.1 hedge.2.2.1.symm, lt_of_le_of_ne ht.2 hedge.2.2.2⟩,
      (atHeight_coords z).symm⟩
  refine ⟨S, ?_, ?_, trap_argument_count hab.le hw.le S hfa hfin hS hI⟩
  · intro z
    refine ⟨fun hz ↦ ⟨hI z hz, ((hS z).mp hz).2⟩, ?_⟩
    rintro ⟨⟨u, hu, t, ht, rfl⟩, hz⟩
    exact (hS _).mpr ⟨atHeight_mem_trapRect hab.le hw.le (Ioo_subset_Icc_self hu)
      (Ioo_subset_Icc_self ht), hz⟩
  · intro z hz
    obtain ⟨hR, hz₀⟩ := (hS z).mp hz
    exact Nat.pos_of_ne_zero ((hpos z hR).mpr hz₀)

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.trap_argument_principle' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.trap_argument_principle
