module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Finite zero sets and analytic multiplicities for the cosine sums. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Filter Set
open scoped Topology

private theorem zeta_eventually_ne_zero_punctured (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, riemannZeta w ≠ 0 := by
  rcases eq_or_ne z 1 with rfl | hz
  · filter_upwards [riemannZeta_residue_one.eventually_ne one_ne_zero] with w hw hzero
    exact hw (by rw [hzero, mul_zero])
  · rw [← not_frequently]
    intro hfreq
    have hconnected : IsConnected ({1}ᶜ : Set ℂ) :=
      isConnected_compl_singleton_of_one_lt_rank (by simp) 1
    have heq := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hconnected.isPreconnected (by simpa using hz) hfreq
    have hzero : riemannZeta 0 = 0 := heq (by simp)
    norm_num [riemannZeta_zero] at hzero

theorem zeta_strip {z : ℂ} (hzero : riemannZeta z = 0) (him : 0 < z.im) :
    0 < z.re ∧ z.re < 1 := by
  have hre₀ : 0 < z.re := by
    by_contra! hre
    have hneg : ∀ n : ℕ, z ≠ -n := by rintro n rfl; simp at him
    have hone : z ≠ 1 := by rintro rfl; simp at him
    apply riemannZeta_ne_zero_of_one_le_re (s := 1 - z) (by simpa using hre)
    rw [riemannZeta_one_sub hneg hone, hzero, mul_zero]
  have hre₁ : z.re < 1 := lt_of_not_ge fun hre => riemannZeta_ne_zero_of_one_le_re hre hzero
  exact ⟨hre₀,hre₁⟩

/-- Only finitely many zeros of `ζ` have imaginary part in `(0, H]`. -/
theorem finite_positive_zeta_zeros (H : ℝ) :
    {z : ℂ | riemannZeta z = 0 ∧ 0 < z.im ∧ z.im ≤ H}.Finite := by
  have hcodiscrete : {z : ℂ | riemannZeta z = 0}ᶜ ∈ codiscrete ℂ :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mpr zeta_eventually_ne_zero_punctured
  obtain ⟨hclosed, hdiscrete⟩ := compl_mem_codiscrete_iff.mp hcodiscrete
  have hrect : IsCompact (Icc 0 1 ×ℂ Icc 0 H) := isCompact_Icc.reProdIm isCompact_Icc
  have hfinite := (hrect.inter_right hclosed).finite (hdiscrete.mono inter_subset_right)
  refine hfinite.subset ?_
  rintro z ⟨hzero, him, hH⟩
  obtain ⟨hre₀,hre₁⟩ := zeta_strip hzero him
  exact ⟨⟨⟨hre₀.le, hre₁.le⟩, ⟨him.le, hH⟩⟩, hzero⟩

/-- Every zero of `ζ` with positive imaginary part has positive analytic multiplicity. -/
theorem analyticOrderNatAt_riemannZeta_pos {z : ℂ} (hzero : riemannZeta z = 0)
    (him : 0 < z.im) : 0 < analyticOrderNatAt riemannZeta z := by
  have hz : z ≠ 1 := by
    rintro rfl
    simp at him
  have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hz)
  have hfinite : analyticOrderAt riemannZeta z ≠ ⊤ := by
    intro htop
    have hfreq : ∃ᶠ w in 𝓝[≠] z, riemannZeta w = 0 :=
      ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
    exact hfreq (zeta_eventually_ne_zero_punctured z)
  apply Nat.pos_of_ne_zero
  intro h
  apply ha.analyticOrderAt_ne_zero.mpr hzero
  rw [← Nat.cast_analyticOrderNatAt hfinite, h, Nat.cast_zero]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.finite_positive_zeta_zeros' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.finite_positive_zeta_zeros

/-- info: 'LegendreConjecture.OneSidedZeros.analyticOrderNatAt_riemannZeta_pos' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.analyticOrderNatAt_riemannZeta_pos
