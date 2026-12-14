module

public import LegendreConjecture.XiGrowth
public import LegendreConjecture.XiDisk
public import LegendreConjecture.XiZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Finset.Preimage
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-! The genus-one expansion for the logarithmic derivative of Riemann's xi function. -/

@[expose] public section

namespace ZetaPrimeTrap

open Filter Set
open scoped Topology

/-- Under RH, the disk expansions of ξ′/ξ converge to its canonical zero sum. -/
theorem xi_hadamard_of_rh (rh : RiemannHypothesis) : XiHadamardLogDerivative := by
  classical
  have ha : ∀ z, AnalyticAt ℂ xi z := xi_differentiable.analyticAt
  have h0 : xi 0 ≠ 0 := by norm_num [xi]
  have hn : xi ⁻¹' ({0} : Set ℂ)ᶜ ∈ codiscrete ℂ :=
    AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ ↦ ha z) h0
  have hfinite (r : ℝ) : {z : ℂ | xi z = 0 ∧ ‖z‖ ≤ 4 * r}.Finite := by
    have hc := isCompact_closedBall (0 : ℂ) (4 * r)
    have hd : xi ⁻¹' ({0} : Set ℂ)ᶜ ∈ codiscreteWithin (Metric.closedBall 0 (4 * r)) :=
      codiscreteWithin_mono (subset_univ _) hn
    refine (hc.finite_sdiff_of_mem_codiscreteWithin hd).subset ?_
    intro z hz
    simpa [and_comm] using hz
  let S (r : ℝ) : Finset ℂ := (hfinite r).toFinset
  have hS (r : ℝ) (z : ℂ) : z ∈ S r ↔ xi z = 0 ∧ ‖z‖ ≤ 4 * r :=
    (hfinite r).mem_toFinset
  let e : NontrivialZero ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
  let T (r : ℝ) : Finset NontrivialZero := (S r).preimage e e.injective.injOn
  have hT (r : ℝ) (ρ : NontrivialZero) : ρ ∈ T r ↔ ‖ρ.val‖ ≤ 4 * r :=
    Finset.mem_preimage.trans ((hS r ρ.val).trans
      (and_iff_right ((xi_zero_iff rh ρ.val).mpr ρ.property)))
  have hmap (r : ℝ) : (T r).map e = S r := by
    ext z
    rw [Finset.mem_map, hS]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact (hS r ρ.val).mp (Finset.mem_preimage.mp hρ)
    · rintro ⟨hz, hzR⟩
      exact ⟨⟨z, (xi_zero_iff rh z).mp hz⟩, (hT r _).mpr hzR, rfl⟩
  have hTend : Tendsto T atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro r R hr ρ hρ
      exact (hT R ρ).mpr ((hT r ρ).mp hρ |>.trans (by linarith))
    · intro ρ
      exact ⟨‖ρ.val‖, (hT _ ρ).mpr (by linarith [norm_nonneg ρ.val])⟩
  refine ⟨logDeriv xi 0, fun s hs ↦ ?_⟩
  have hsum := summable_hadamardTerm rh s
  refine ⟨hsum, ?_⟩
  have hreindex (r : ℝ) :
      (∑ z ∈ S r, (analyticOrderNatAt xi z : ℂ) * ((s - z)⁻¹ + z⁻¹)) =
        ∑ ρ ∈ T r, hadamardTerm s ρ := by
    rw [← hmap r, Finset.sum_map]
    exact Finset.sum_congr rfl fun ρ _ ↦ by
      simp only [hadamardTerm, show e ρ = ρ.val from rfl, xi_order rh]
  let A (r : ℝ) := ∑ ρ ∈ T r, hadamardTerm s ρ
  have hA : Tendsto A atTop (𝓝 (∑' ρ, hadamardTerm s ρ)) :=
    hsum.hasSum.comp hTend
  obtain ⟨M, hM, hMlim⟩ := xi_subquadratic
  have hinv : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hC : Tendsto (fun r : ℝ ↦ |Real.log ‖xi 0‖| / r ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul |Real.log ‖xi 0‖|
  have hlim : Tendsto (fun r ↦ 16 * (M r + |Real.log ‖xi 0‖|) / r ^ 2 * ‖s‖)
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc, add_div, add_zero, mul_zero, zero_mul] using
      ((hMlim.add hC).const_mul 16).mul_const ‖s‖
  have herr : ∀ᶠ r : ℝ in atTop,
      ‖logDeriv xi s - logDeriv xi 0 - A r‖ ≤ 16 * (M r + |Real.log ‖xi 0‖|) / r ^ 2 * ‖s‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * ‖s‖)] with r hr hsR
    obtain ⟨hpos, hgrowth⟩ := hM r hr
    simpa only [A, hreindex] using
      logDeriv_disk_difference ha h0 hr hpos hgrowth (S r) (hS r) hs (by linarith)
  have hnorm := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := logDeriv xi s - logDeriv xi 0)).sub hA).norm hlim herr
  have heq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.xi_hadamard_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.xi_hadamard_of_rh
