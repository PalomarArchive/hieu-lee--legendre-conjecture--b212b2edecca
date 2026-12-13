module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

/-! Removing finitely many zeros from an entire function. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter
open scoped BigOperators Topology

private theorem remove_zero (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    {c : ℂ} (hc : f c ≠ 0) (p : ℂ) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ g p ≠ 0 ∧
      (∀ z : ℂ, f z = (z - p) ^ analyticOrderNatAt f p * g z) ∧
      (∀ q : ℂ, q ≠ p → analyticOrderNatAt f q = analyticOrderNatAt g q) := by
  have hfinite : analyticOrderAt f p ≠ ⊤ := by
    intro htop
    have hzero := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero p hf).mp htop
    exact hc (congrFun hzero c)
  obtain ⟨u, hu, hup, hlocal⟩ := ((hf p).analyticOrderNatAt_eq_iff hfinite).mp rfl
  let m := analyticOrderNatAt f p
  let g (z : ℂ) := if z = p then u p else f z / (z - p) ^ m
  have hpower (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ (w - p) ^ m) z :=
    (analyticAt_id.sub analyticAt_const).pow m
  have hpower_ne (z : ℂ) (hz : z ≠ p) : (z - p) ^ m ≠ 0 :=
    pow_ne_zero m (sub_ne_zero.mpr hz)
  have hg (z : ℂ) : AnalyticAt ℂ g z := by
    rcases eq_or_ne z p with hzp | hz
    · subst z
      apply hu.congr
      filter_upwards [hlocal] with w hw
      by_cases hwp : w = p
      · simp [g, hwp]
      · simp only [g, ite_eq_right hwp]
        exact ((div_eq_iff (hpower_ne w hwp)).mpr
          (by simpa only [smul_eq_mul, mul_comm] using hw)).symm
    · refine ((hf z).div (hpower z) (hpower_ne z hz)).congr ?_
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact (ite_eq_right hw).symm
  have hfactor (z : ℂ) : f z = (z - p) ^ m * g z := by
    rcases eq_or_ne z p with rfl | hz
    · simpa only [g, ite_eq_left rfl, smul_eq_mul] using hlocal.self_of_nhds
    · rw [show g z = f z / (z - p) ^ m from ite_eq_right hz, mul_comm,
        div_mul_cancel₀ _ (hpower_ne z hz)]
  refine ⟨g, hg, by simpa [g] using hup, hfactor, ?_⟩
  intro q hq
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr (Eventually.of_forall hfactor),
    ← Pi.mul_def, analyticOrderAt_mul (hpower q) (hg q),
    (hpower q).analyticOrderAt_eq_zero.mpr (hpower_ne q hq), zero_add]

/-- Factor out the full multiplicities at a finite set of points of a nonzero entire function. -/
theorem remove_zeros (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) {c : ℂ} (hc : f c ≠ 0)
    (S : Finset ℂ) : ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ (∀ z ∈ S, g z ≠ 0) ∧
      ∀ z : ℂ, f z = (∏ p ∈ S, (z - p) ^ analyticOrderNatAt f p) * g z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | insert p S hp ih =>
    obtain ⟨h, hh, hhp, hfactor, horder⟩ := remove_zero f hf hc p
    have hhc : h c ≠ 0 := fun hz ↦ hc (by simpa only [hz, mul_zero] using hfactor c)
    obtain ⟨g, hg, hgS, hgf⟩ := ih h hh hhc
    have hgp : g p ≠ 0 := fun hz ↦ hhp (by simpa only [hz, mul_zero] using hgf p)
    refine ⟨g, hg, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hgp
      · exact hgS z hz
    · intro z
      have hprod : (∏ q ∈ S, (z - q) ^ analyticOrderNatAt h q) =
          ∏ q ∈ S, (z - q) ^ analyticOrderNatAt f q := by
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        rw [horder q (fun heq ↦ hp (heq ▸ hq))]
      rw [hfactor z, hgf z, hprod, Finset.prod_insert hp, mul_assoc]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.remove_zeros' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.remove_zeros
