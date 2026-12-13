module

public import LegendreConjecture.ZetaCircles
import LegendreConjecture.LogTransformDecay
import LegendreConjecture.ZetaDiskMass
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute summability of the zeta residues of a smooth logarithmic transform. -/

public section

namespace LegendreConjecture.OneSidedZeros

open scoped ContDiff

/-- Fourth-order decay of the transform dominates the quadratic mass of zeta zeros. -/
theorem summable_realResidue {A : ℝ} (ha : 1 ≤ A)
    (hg : ∀ s : ℂ, s ≠ 1 → ‖(s - 1) * riemannZeta s‖ ≤ Real.exp (A * (1 + ‖s‖)^2))
    {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hs : ∀ y, y ≤ 0 → F y = 0) : Summable (realResidue (logTransform F)) := by
  classical
  obtain ⟨K, hK, hmass⟩ := disk_mass ha hg
  obtain ⟨C, hC, hdecay⟩ := logTransform_decay hf hc hs 4
  have hK_nonneg : 0 ≤ K := zero_le_one.trans hK
  let g (p : ℂ) := ‖realResidue (logTransform F) p‖
  let shell (p : ℂ) := ⌊‖p - 2‖⌋₊
  let majorant (k : ℕ) := 4 * K * C / ((k : ℝ) + 1)^2
  have hmajorant : Summable majorant := by
    have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hshift := (summable_nat_add_iff 1).2 hp
    simpa only [majorant, Nat.cast_add, Nat.cast_one, mul_one_div] using
      hshift.mul_left (4 * K * C)
  refine Summable.of_norm (summable_of_sum_le (c := g 1 + ∑' k, majorant k)
    (fun p ↦ norm_nonneg (realResidue (logTransform F) p)) fun T ↦ ?_)
  let V := T.filter (fun p ↦ riemannZeta p = 0)
  have hzero (p : ℂ) (hp : p ∈ V) : riemannZeta p = 0 := (Finset.mem_filter.mp hp).2
  have hshell (k : ℕ) : ∑ p ∈ V.filter (fun p ↦ shell p = k), g p ≤ majorant k := by
    let U := V.filter (fun p ↦ shell p = k)
    let d : ℝ := (k : ℝ) + 1
    have hd : 0 < d := by dsimp [d]; positivity
    have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    obtain ⟨S, _, hS, _, hS_mass, _, _⟩ := hmass ((k : ℝ) + 2)
      (le_add_of_nonneg_left hk_nonneg)
    have hrange (p : ℂ) (hk : shell p = k) :
        (k : ℝ) ≤ ‖p - 2‖ ∧ ‖p - 2‖ < (k : ℝ) + 1 :=
      (Nat.floor_eq_iff (norm_nonneg _)).mp hk
    have hUS : U ⊆ S := by
      intro p hp
      obtain ⟨hpV, hk⟩ := Finset.mem_filter.mp hp
      exact (hS p).2 ⟨by linarith [(hrange p hk).2], hzero p hpV⟩
    have hpoint (p : ℂ) (hp : p ∈ U) :
        g p ≤ (analyticOrderNatAt regularZeta p : ℝ) * (C / d^4) := by
      obtain ⟨hpV, hk⟩ := Finset.mem_filter.mp hp
      have hz := hzero p hpV
      have hp1 : p ≠ 1 := fun h ↦ riemannZeta_one_ne_zero (h ▸ hz)
      have hre : p.re ≤ 2 := by
        have hlt : p.re < 1 := lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz
        linarith
      have hd_le : d ≤ 1 + ‖p - 2‖ := by
        dsimp [d]
        linarith only [(hrange p hk).1]
      have hW : ‖logTransform F p‖ ≤ C / d^4 := by
        apply (le_div_iff₀ (pow_pos hd 4)).2
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hd_le 4)
          (norm_nonneg _)).trans (hdecay p hre)
      simp only [g, realResidue, ite_eq_right hp1, ite_eq_left hz, norm_mul, norm_neg,
        Real.norm_natCast, ← regular_order hp1]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hW) (Nat.cast_nonneg _)
    have hmass_U : (∑ p ∈ U, (analyticOrderNatAt regularZeta p : ℝ)) ≤ K * ((k : ℝ) + 2)^2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hUS (fun _ _ _ ↦ Nat.cast_nonneg _)).trans hS_mass
    have hk_sq : ((k : ℝ) + 2)^2 ≤ (2 * d)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      dsimp [d]
      linarith
    calc
      ∑ p ∈ U, g p ≤ ∑ p ∈ U, (analyticOrderNatAt regularZeta p : ℝ) * (C / d^4) :=
        Finset.sum_le_sum hpoint
      _ = (∑ p ∈ U, (analyticOrderNatAt regularZeta p : ℝ)) * (C / d^4) := by
        rw [Finset.sum_mul]
      _ ≤ (K * ((k : ℝ) + 2)^2) * (C / d^4) :=
        mul_le_mul_of_nonneg_right hmass_U (by positivity)
      _ ≤ (K * (2 * d)^2) * (C / d^4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_sq hK_nonneg) (by positivity)
      _ = majorant k := by
        change (K * (2 * d)^2) * (C / d^4) = 4 * K * C / d^2
        field_simp [hd.ne']
        ring
  have hV : (∑ p ∈ V, g p) ≤ ∑' k, majorant k := calc
    (∑ p ∈ V, g p) = ∑ k ∈ V.image shell, ∑ p ∈ V.filter (fun p ↦ shell p = k), g p :=
      (Finset.sum_fiberwise_of_maps_to (fun _ ↦ Finset.mem_image_of_mem shell) g).symm
    _ ≤ ∑ k ∈ V.image shell, majorant k := Finset.sum_le_sum fun k _ ↦ hshell k
    _ ≤ _ := hmajorant.sum_le_tsum _ (fun _ _ ↦ by dsimp [majorant]; positivity)
  change (∑ p ∈ T, g p) ≤ _
  calc
    (∑ p ∈ T, g p) ≤ ∑ p ∈ insert 1 T, g p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) (fun _ _ _ ↦ norm_nonneg _)
    _ = ∑ p ∈ insert 1 V, g p := by
      symm
      apply Finset.sum_subset (Finset.insert_subset_insert 1 (Finset.filter_subset _ _))
      intro p hp hnot
      have hp1 : p ≠ 1 := fun h ↦ hnot (h ▸ Finset.mem_insert_self 1 V)
      have hpT : p ∈ T := (Finset.mem_insert.mp hp).resolve_left hp1
      have hpz : riemannZeta p ≠ 0 := fun hz ↦ hnot
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpT, hz⟩))
      simp [g, realResidue, hp1, hpz]
    _ = g 1 + ∑ p ∈ V, g p := Finset.sum_insert (by simp [V, riemannZeta_one_ne_zero])
    _ ≤ _ := add_le_add le_rfl hV

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.summable_realResidue' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.summable_realResidue
