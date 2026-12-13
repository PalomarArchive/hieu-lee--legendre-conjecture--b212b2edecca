module

public import LegendreConjecture.LinearSieve
import LegendreConjecture.NearEnvelope
import LegendreConjecture.SineMajorant
import LegendreConjecture.EnvelopeSum
import LegendreConjecture.FarEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the negative part of the linear kernel against the local prime sieve. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset Real Filter

private theorem envelope : ∃ a : ℕ → ℝ, (∀ j, 0 ≤ a j) ∧
    (∀ N, (∑ j ∈ range (14336 + N), a j) ≤ 50013 / 800) ∧
    ∀ j : ℕ, ∀ u : ℝ, 1 < |u| → 1 + (j : ℝ) / 2048 ≤ |u| →
      |u| ≤ 1 + ((j : ℝ) + 1) / 2048 → -fullKernel u ≤ a j := by
  obtain ⟨b,hb,hs,hnear⟩ := cell_sum
  let x := fun j : ℕ ↦ 1 + (j : ℝ) / 2048
  let f := fun j ↦ 80 / (x j)^3
  let a := fun j ↦ if j < 14336 then b j else f j - f (j+1)
  have hx (j : ℕ) : x (j+1) = x j + 1/2048 := by unfold x; push_cast; ring
  have hp (j : ℕ) : 0 < x j := by unfold x; positivity
  refine ⟨a,fun j ↦ ?_,fun N ↦ ?_,fun j u hu hl hr ↦ ?_⟩
  · unfold a
    split
    · exact hb _
    · apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 80) (pow_pos (hp j) 3)
        (pow_le_pow_left₀ (hp j).le (by rw [hx]; linarith) 3)
  · rw [sum_range_add]
    have hs' : (∑ j ∈ range 14336, a j) ≤ 1559 / 25 := by
      refine le_trans (le_of_eq (sum_congr rfl fun j hj ↦ ?_)) hs
      exact ite_eq_left (mem_range.mp hj)
    have ht : (∑ j ∈ range N, a (14336+j)) = f 14336 - f (14336+N) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih,
          show a (14336+n) = f (14336+n) - f (14336+n+1) from ite_eq_right (by omega)]
        rw [← Nat.add_assoc]
        ring
    have h0 : f 14336 = 5/32 := by norm_num [f,x]
    have he : 0 ≤ f (14336+N) := by unfold f x; positivity
    rw [ht,h0]
    linarith only [hs',he]
  · unfold a
    split
    · exact (near_cell (fun _ ht hu ↦ sine_majorant ht hu) j u hu hl hr).trans (hnear j)
    · unfold f
      rw [hx]
      rw [show 80 / x j ^ 3 - 80 / (x j + 1 / 2048)^3 =
        80 * (1 / x j^3 - 1 / (x j + 1 / 2048)^3) by ring]
      apply far_envelope _ hl
      have hj : (14336 : ℝ) ≤ j := by exact_mod_cast (show 14336 ≤ j by omega)
      linarith

private theorem negative_sum_bound {ι : Type*} (S : Finset ι) (u : ι → ℝ) {w B : ℝ} (hB : 0 ≤ B)
    (hw : 0 ≤ w) (hu : ∀ i ∈ S, 1 < |u i|)
    (hb : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1 / 2048, w) ≤ B / 2048) :
    (∑ i ∈ S, w * (-fullKernel (u i))) ≤ B / 1024 * (50013 / 800) := by
  obtain ⟨a,ha,hs,hcap⟩ := envelope
  let j := fun i ↦ ⌊2048 * (|u i| - 1)⌋₊
  let N := S.sup j
  have hmap : ∀ i ∈ S, j i ∈ range (14336+N) := by
    intro i hi
    have h : j i ≤ N := le_sup hi
    exact mem_range.mpr (by omega)
  have hloc (i : ι) (hi : i ∈ S) :
      1 + (j i : ℝ) / 2048 ≤ |u i| ∧ |u i| ≤ 1 + ((j i : ℝ) + 1) / 2048 := by
    have h1 : (j i : ℝ) ≤ 2048 * (|u i| - 1) := Nat.floor_le (by linarith [hu i hi])
    have h2 : 2048 * (|u i| - 1) < (j i : ℝ) + 1 := Nat.lt_floor_add_one _
    constructor <;> linarith only [h1,h2]
  have hmass (k : ℕ) : (∑ i ∈ S with j i = k, w) ≤ B / 1024 := by
    let U := S.filter (fun i ↦ j i = k)
    let x := 1 + (k : ℝ) / 2048
    have hv (i : ι) (hi : i ∈ U) : x ≤ |u i| ∧ |u i| ≤ x + 1 / 2048 := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      have h := hloc i h1
      rw [h2] at h
      exact ⟨h.1,by unfold x; linarith⟩
    have hr : (∑ i ∈ U with 0 ≤ u i, w) ≤ B / 2048 := by
      refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ hw).trans (hb x)
      intro i hi
      obtain ⟨hiU,hpos⟩ := mem_filter.mp hi
      have h := hv i hiU
      rw [abs_of_nonneg hpos] at h
      exact mem_filter.mpr ⟨(mem_filter.mp hiU).1,h⟩
    have hl : (∑ i ∈ U with ¬0 ≤ u i, w) ≤ B / 2048 := by
      refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ hw).trans (hb (-(x+1/2048)))
      intro i hi
      obtain ⟨hiU,hneg⟩ := mem_filter.mp hi
      have h := hv i hiU
      rw [abs_of_neg (lt_of_not_ge hneg)] at h
      exact mem_filter.mpr ⟨(mem_filter.mp hiU).1,by constructor <;> linarith only [h.1,h.2]⟩
    change (∑ i ∈ U, w) ≤ _
    rw [← sum_filter_add_sum_filter_not U (fun i ↦ 0 ≤ u i)]
    linarith only [hr,hl]
  calc
    _ ≤ ∑ i ∈ S, w * a (j i) := sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hcap _ _ (hu i hi) (hloc i hi).1 (hloc i hi).2) hw
    _ = ∑ k ∈ range (14336+N), (∑ i ∈ S with j i = k, w) * a k := by
      rw [← sum_fiberwise_of_maps_to hmap]
      apply sum_congr rfl
      intro k _
      rw [sum_mul]
      exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
    _ ≤ ∑ k ∈ range (14336+N), B / 1024 * a k :=
      sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hmass k) (ha k)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hs N) (by positivity)

/-- Cost of the entire negative exterior in terms of a local density bound. -/
theorem exterior_budget {B : ℝ} (hB : 0 ≤ B) (h : LinearDensityBound B) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ n^2 ≤ 2 * p ∧ p ≤ 2 * n^2) →
      (∀ p ∈ S, 1 < |linearOffset n p|) →
      (∑ p ∈ S, 2 * log n / n * (-fullKernel (linearOffset n p))) ≤ B / 1024 * (50013 / 800) := by
  filter_upwards [h] with n hn
  intro S hS hu
  exact negative_sum_bound S _ hB (div_nonneg (mul_nonneg (by norm_num)
    (log_natCast_nonneg n)) (Nat.cast_nonneg n)) hu (hn S hS)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.exterior_budget' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exterior_budget
