module

public import LegendreConjecture.CurvatureKernel
public import LegendreConjecture.CurvatureGrid

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximation of the cutoff weight by its samples on a finite integer grid. -/

public section
noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Finset Filter

private theorem one_sided_grid_tail (J : Finset ℤ) (x : ℝ) {r : ℝ}
    (hr : 2 ≤ r) (hJ : ∀ k ∈ J, r ≤ (k : ℝ) - x) :
    (∑ k ∈ J, 1 / ((k : ℝ) - x) ^ 2) ≤ 1 / (r - 1) := by
  let c : ℤ := ⌈x + r⌉
  have hc : x + r ≤ (c : ℝ) := Int.le_ceil _
  obtain ⟨m, hm⟩ := J.finite_toSet.bddAbove
  let t := max c (m + 1)
  let N := (t - c).toNat
  have hsub : J ⊆ Ico c t := by
    intro k hk
    refine mem_Ico.mpr ⟨Int.ceil_le.mpr (by linarith [hJ k hk]), ?_⟩
    have hkm : k ≤ m := hm hk
    exact (Int.lt_add_one_iff.mpr hkm).trans_le (le_max_right _ _)
  let f (n : ℕ) : ℝ := 1 / (r + n - 1)
  have hf (n : ℕ) : 0 < r + (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    (∑ k ∈ J, 1 / ((k : ℝ) - x) ^ 2) ≤ ∑ k ∈ Ico c t, 1 / ((k : ℝ) - x) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ∑ n ∈ range N, 1 / (((c : ℝ) + n) - x) ^ 2 := by
      rw [Int.Ico_eq_finset_map, sum_map]
      simp only [N, Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
        Int.cast_add, Int.cast_natCast]
    _ ≤ ∑ n ∈ range N, (f n - f (n + 1)) := by
      apply sum_le_sum
      intro n _
      have hpos : 0 < r + (n : ℝ) := by linarith [hf n]
      have hd : r + (n : ℝ) ≤ (c : ℝ) + n - x := by linarith
      calc
        1 / ((c : ℝ) + n - x) ^ 2 ≤ 1 / (r + n) ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hd 2)
        _ ≤ 1 / ((r + n - 1) * (r + n)) :=
          one_div_le_one_div_of_le (mul_pos (hf n) hpos) (by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hpos.le)
        _ = f n - f (n + 1) := by
          have he : r + ((n + 1 : ℕ) : ℝ) - 1 = r + n := by
            push_cast
            ring
          simp only [f, he]
          field_simp [ne_of_gt (hf n), ne_of_gt hpos]
          ring
    _ = f 0 - f N := sum_range_sub' f N
    _ ≤ 1 / (r - 1) := by
      simpa [f] using sub_le_self (f 0) (div_nonneg zero_le_one (hf N).le)

private theorem left_grid_tail (J : Finset ℤ) (x : ℝ) {r : ℝ}
    (hr : 2 ≤ r) (hJ : ∀ k ∈ J, r ≤ x - (k : ℝ)) :
    (∑ k ∈ J, 1 / (x - (k : ℝ)) ^ 2) ≤ 1 / (r - 1) := by
  let e : ℤ ↪ ℤ := (Equiv.neg ℤ).toEmbedding
  have hneg : ∀ k ∈ J.map e, r ≤ (k : ℝ) - (-x) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hk
    simpa [e, sub_eq_add_neg, add_comm] using hJ j hj
  simpa [e, sum_map, sub_eq_add_neg, add_comm] using
    one_sided_grid_tail (J.map e) (-x) hr hneg

/-- Sampling the clamped pair cutoff on a finite grid incurs a uniform interpolation error. -/
theorem gridWeight_approx {b : ℝ} (hb : 0 < b) {L : ℕ} (hL : 2 ≤ L) {x : ℝ}
    (hx : 0 ≤ x) :
    |gridWeight b x - ∑ k ∈ gridRange b L, gridWeight b k * cardinalKernel (x - k)| ≤
      2 * L / b + 16 / (L : ℝ) := by
  let w (k : ℤ) := if k ∈ gridRange b L then gridWeight b k else 0
  let K (k : ℤ) := cardinalKernel (x - k)
  have hr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hw (k : ℤ) : w k ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hk : k ∈ gridRange b L
    · simpa only [w, ite_eq_left hk] using gridWeight_mem hb (k : ℝ)
    · simp [w, hk]
  have hw_near (k : ℤ) (hk : |x - (k : ℝ)| ≤ L) : w k = gridWeight b k := by
    have hlo : -(L : ℤ) ≤ k := by
      exact_mod_cast (show -(L : ℝ) ≤ (k : ℝ) by linarith [(abs_le.mp hk).2])
    by_cases hhi : k ≤ ⌊b⌋
    · exact ite_eq_left (mem_Icc.mpr ⟨hlo, hhi⟩)
    · have hkb : b ≤ (k : ℝ) := (Int.floor_lt.mp (lt_of_not_ge hhi)).le
      simp [w, gridWeight_zero hb hkb]
  have hK (k : ℤ) : 0 ≤ K k := cardinalKernel_nonneg _
  let right (k : ℤ) : ℝ := if (L : ℝ) ≤ (k : ℝ) - x then 1 / ((k : ℝ) - x) ^ 2 else 0
  let left (k : ℤ) : ℝ := if (L : ℝ) ≤ x - (k : ℝ) then 1 / (x - (k : ℝ)) ^ 2 else 0
  have hpoint (k : ℤ) :
      |gridWeight b x - w k| * K k ≤ (2 * L / b) * K k + right k + left k := by
    have hd : |gridWeight b x - w k| ≤ 1 := by
      have h := gridWeight_mem hb x
      exact abs_le.mpr ⟨by linarith [h.1, (hw k).2], by linarith [h.2, (hw k).1]⟩
    have hbase : 0 ≤ (2 * L / b) * K k := mul_nonneg (by positivity) (hK k)
    by_cases hk : (L : ℝ) ≤ (k : ℝ) - x
    · have hk0 : x - (k : ℝ) ≠ 0 := by linarith
      have hleft : ¬ (L : ℝ) ≤ x - (k : ℝ) := by linarith
      have ht : K k ≤ 1 / ((k : ℝ) - x) ^ 2 :=
        (cardinalKernel_tail hk0).trans_eq (congrArg (1 / ·) (sub_sq_comm _ _))
      simp only [right, left, ite_eq_left hk, ite_eq_right hleft, add_zero]
      exact (mul_le_of_le_one_left (hK k) hd).trans (ht.trans (le_add_of_nonneg_left hbase))
    · by_cases hk' : (L : ℝ) ≤ x - (k : ℝ)
      · have hk0 : x - (k : ℝ) ≠ 0 := by linarith
        simp only [right, left, ite_eq_right hk, ite_eq_left hk', add_zero]
        exact (mul_le_of_le_one_left (hK k) hd).trans
          ((cardinalKernel_tail hk0).trans (le_add_of_nonneg_left hbase))
      · have hnear : |x - (k : ℝ)| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
        simp only [right, left, ite_eq_right hk, ite_eq_right hk', add_zero]
        rw [hw_near k hnear]
        exact mul_le_mul_of_nonneg_right
          ((gridWeight_lipschitz hb x (k : ℝ)).trans
            (div_le_div_of_nonneg_right (by linarith) hb.le)) (hK k)
  have hsK : HasSum (fun k ↦ gridWeight b x * K k) (gridWeight b x) := by
    simpa only [mul_one] using (cardinalKernel_sum x).mul_left (gridWeight b x)
  have hsW : HasSum (fun k ↦ w k * K k)
      (∑ k ∈ gridRange b L, gridWeight b k * K k) := by
    have heq : (∑ k ∈ gridRange b L, w k * K k) =
        ∑ k ∈ gridRange b L, gridWeight b k * K k :=
      sum_congr rfl (fun k hk ↦ by simp [w, hk])
    rw [← heq]
    exact hasSum_sum_of_ne_finset_zero (fun k hk ↦ by simp [w, hk])
  have hs := hsK.sub hsW
  change Tendsto (fun J : Finset ℤ ↦ ∑ k ∈ J, (gridWeight b x * K k - w k * K k))
    atTop _ at hs
  refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hs) ?_
  filter_upwards [] with J
  have hmass : (∑ k ∈ J, K k) ≤ 1 := by
    rw [← (cardinalKernel_sum x).tsum_eq]
    exact (cardinalKernel_sum x).summable.sum_le_tsum J (fun k _ ↦ hK k)
  have hright : (∑ k ∈ J, right k) ≤ 1 / ((L : ℝ) - 1) := by
    rw [show (∑ k ∈ J, right k) =
      ∑ k ∈ J.filter (fun k : ℤ ↦ (L : ℝ) ≤ (k : ℝ) - x), 1 / ((k : ℝ) - x) ^ 2
      from (sum_filter _ _).symm]
    exact one_sided_grid_tail _ x hr (fun k hk ↦ (mem_filter.mp hk).2)
  have hleft : (∑ k ∈ J, left k) ≤ 1 / ((L : ℝ) - 1) := by
    rw [show (∑ k ∈ J, left k) =
      ∑ k ∈ J.filter (fun k : ℤ ↦ (L : ℝ) ≤ x - (k : ℝ)), 1 / (x - (k : ℝ)) ^ 2
      from (sum_filter _ _).symm]
    exact left_grid_tail _ x hr (fun k hk ↦ (mem_filter.mp hk).2)
  have herr : 1 / ((L : ℝ) - 1) + 1 / ((L : ℝ) - 1) ≤ 16 / (L : ℝ) := by
    rw [← add_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  simp only [Function.comp_apply, ← sub_mul]
  calc
    |∑ k ∈ J, (gridWeight b x - w k) * K k| ≤
        ∑ k ∈ J, |(gridWeight b x - w k) * K k| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ J, ((2 * L / b) * K k + right k + left k) := by
      exact sum_le_sum (fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hK k)]; exact hpoint k)
    _ ≤ 2 * L / b + 16 / (L : ℝ) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
      have hmain := mul_le_mul_of_nonneg_left hmass
        (show 0 ≤ 2 * (L : ℝ) / b by positivity)
      linarith

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.gridWeight_approx' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.gridWeight_approx
