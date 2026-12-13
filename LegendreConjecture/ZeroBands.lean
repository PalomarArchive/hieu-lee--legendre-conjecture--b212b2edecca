module

public import LegendreConjecture.ZetaUnitCount
public import LegendreConjecture.ExactCosineCriterion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds on raw partial sums from the local count, with no hypothesis on the zeros. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Finset Real ExactCosineCriterion

def zeroMass (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z

def positiveZeros (V : ℝ) := (finite_positive_zeta_zeros V).toFinset

@[simp] theorem mem_positiveZeros {z : ℂ} {V : ℝ} :
    z ∈ positiveZeros V ↔ riemannZeta z = 0 ∧ 0 < z.im ∧ z.im ≤ V := by
  simp [positiveZeros]

theorem zeroMass_nonneg (z : ℂ) : 0 ≤ zeroMass z := by unfold zeroMass; positivity

/-- The same unit-bin constant works for every subfamily below height H. -/
def UnitMass (H B : ℝ) : Prop :=
  ∀ S ⊆ positiveZeros H, ∀ x : ℝ,
    (∑ z ∈ S with x ≤ z.im ∧ z.im ≤ x + 1, zeroMass z) ≤ B

theorem unitMass_logarithmic :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H : ℝ, 0 ≤ H → UnitMass H (K * log (H + 10)) := by
  obtain ⟨K, hK, h⟩ := zeta_unit_count
  refine ⟨K, hK, ?_⟩
  intro H hH S hS x
  let t := min (max x 0) H
  have ht : 0 ≤ t := le_min (le_max_right _ _) hH
  have htH : t ≤ H := min_le_right _ _
  refine le_trans (h t _ ?_) (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (by rw [abs_of_nonneg ht]; linarith)) (by linarith : 0 ≤ K))
  intro z hz
  obtain ⟨hs, h1, h2⟩ := mem_filter.mp hz
  obtain ⟨h0, hi, hu⟩ := mem_positiveZeros.mp (hS hs)
  have hzt : t ≤ z.im := (min_le_left _ _).trans (max_le h1 hi.le)
  have hzt' : x ≤ t := le_min (le_max_left _ _) (h1.trans hu)
  exact ⟨h0, hi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem positiveZeros_mono {v w : ℝ} (h : v ≤ w) : positiveZeros v ⊆ positiveZeros w := by
  intro z hz
  obtain ⟨h0, hi, hu⟩ := mem_positiveZeros.mp hz
  exact mem_positiveZeros.mpr ⟨h0, hi, hu.trans h⟩

theorem UnitMass.band {H B v w : ℝ} (hb : UnitMass H B) (hB : 0 ≤ B)
    (S : Finset ℂ) (hS : S ⊆ positiveZeros H) (hvw : v ≤ w)
    (hs : ∀ z ∈ S, v ≤ z.im ∧ z.im ≤ w) :
    (∑ z ∈ S, zeroMass z) ≤ (w - v + 1) * B := by
  let k (z : ℂ) := ⌊z.im - v⌋₊
  let m := ⌊w - v⌋₊ + 1
  have hk (z : ℂ) (hz : z ∈ S) : k z ∈ range m :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (sub_le_sub (hs z hz).2 (le_refl v))))
  have hpart (j : ℕ) : (∑ z ∈ S with k z = j, zeroMass z) ≤ B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ ↦ zeroMass_nonneg z))
      (hb S hS (v + j))
    intro z hz
    obtain ⟨hz', rfl⟩ := mem_filter.mp hz
    have hlo : (k z : ℝ) ≤ z.im - v := Nat.floor_le (sub_nonneg.mpr (hs z hz').1)
    have hhi : z.im - v < (k z : ℝ) + 1 := Nat.lt_floor_add_one _
    exact mem_filter.mpr ⟨hz', by linarith, by linarith⟩
  rw [← sum_fiberwise_of_maps_to hk]
  apply (sum_le_sum (fun j _ ↦ hpart j)).trans
  rw [sum_const, card_range, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hB
  simpa only [m, Nat.cast_add, Nat.cast_one] using
    add_le_add_left (Nat.floor_le (sub_nonneg.mpr hvw)) (1 : ℝ)

theorem UnitMass.increment {H B : ℝ} (hb : UnitMass H B) (hB : 0 ≤ B)
    (n : ℕ) (v w : ℝ) (hvw : v ≤ w) (hw : w ≤ H) :
    |C n w - C n v| ≤ (w - v + 1) * B := by
  let S := positiveZeros w \ positiveZeros v
  let f (z : ℂ) := zeroMass z * cos (z.im * log (squareCenter n))
  change |(∑ z ∈ positiveZeros w, f z) - ∑ z ∈ positiveZeros v, f z| ≤ _
  rw [← sum_sdiff_eq_sub (positiveZeros_mono hvw)]
  calc
    _ ≤ ∑ z ∈ S, |f z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ S, zeroMass z := by
      apply sum_le_sum
      intro z _
      unfold f
      rw [abs_mul, abs_of_nonneg (zeroMass_nonneg _)]
      exact mul_le_of_le_one_right (zeroMass_nonneg _) (abs_cos_le_one _)
    _ ≤ _ := by
      refine hb.band hB S (sdiff_subset.trans (positiveZeros_mono hw)) hvw ?_
      intro z hz
      obtain ⟨hzw, hzv⟩ := mem_sdiff.mp hz
      obtain ⟨h0,hi,hu⟩ := mem_positiveZeros.mp hzw
      exact ⟨le_of_not_ge (fun h ↦ hzv (mem_positiveZeros.mpr ⟨h0,hi,h⟩)), hu⟩

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.unitMass_logarithmic' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.unitMass_logarithmic
