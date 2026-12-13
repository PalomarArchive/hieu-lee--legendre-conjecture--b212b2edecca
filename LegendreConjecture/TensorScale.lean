module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square gaps and finite log-domain mass at the prime scale -/

public section

namespace LegendreConjecture.TensorScale

open MeasureTheory Set
open scoped BigOperators

/-- A point reaching the band from a square gap forces the gap index up to `m * b^49`. -/
theorem index_ge_of_scaled_mem {b m n : ℕ} {y s : ℝ}
    (hb : 2 ≤ b) (hm : 2 ≤ m)
    (hy : y ∈ Ioo ((n : ℝ) ^ 2) (((n : ℝ) + 1) ^ 2))
    (hs : s ∈ Icc (1 / (b : ℝ)) (b : ℝ))
    (hsy : s * y / ((m : ℝ) ^ 2 * (b : ℝ) ^ 100) ∈ Icc (1 / (b : ℝ)) (b : ℝ)) :
    m * b ^ 49 ≤ n := by
  have hb_pos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b from by omega)
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from by omega)
  have hX : 0 < (m : ℝ) ^ 2 * (b : ℝ) ^ 100 := by positivity
  have hy_pos : 0 < y := (sq_nonneg (n : ℝ)).trans_lt hy.1
  have hsq : ((m : ℝ) * (b : ℝ) ^ 49) ^ 2 ≤ y := by
    apply (mul_le_mul_iff_right₀ hb_pos).mp
    calc
      (b : ℝ) * ((m : ℝ) * (b : ℝ) ^ 49) ^ 2 =
          1 / (b : ℝ) * ((m : ℝ) ^ 2 * (b : ℝ) ^ 100) := by
        rw [one_div, inv_mul_eq_div, eq_div_iff hb_pos.ne']
        ring
      _ ≤ s * y := (le_div_iff₀ hX).mp hsy.1
      _ ≤ (b : ℝ) * y := mul_le_mul_of_nonneg_right hs.2 hy_pos.le
  have hlt : (m : ℝ) * (b : ℝ) ^ 49 < (n : ℝ) + 1 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (hsq.trans_lt hy.2)
  have hnat : m * b ^ 49 < n + 1 := by exact_mod_cast hlt
  exact Nat.lt_succ_iff.mp hnat

/-- The least reachable index is attained at the dilation `s = b`. -/
theorem threshold_reachable {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) :
    let t : ℝ := ↑(m * b ^ 49 : ℕ)
    ∃ y ∈ Ioo (t ^ 2) ((t + 1) ^ 2),
      (b : ℝ) ∈ Icc (1 / (b : ℝ)) (b : ℝ) ∧
        (b : ℝ) * y / ((m : ℝ) ^ 2 * (b : ℝ) ^ 100) ∈ Icc (1 / (b : ℝ)) (b : ℝ) := by
  intro t
  have hb_two : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : 0 < (b : ℝ) := by linarith
  have hb_sq : (2 : ℝ) ≤ (b : ℝ) ^ 2 :=
    (show (2 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hb_two 2)
  have hm_one : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from by omega)
  have ht : 1 ≤ t := by
    dsimp only [t]
    push_cast
    exact one_le_mul_of_one_le_of_one_le hm_one (one_le_pow₀ (by linarith))
  have hscale : (m : ℝ) ^ 2 * (b : ℝ) ^ 100 = (b : ℝ) ^ 2 * t ^ 2 := by
    dsimp only [t]
    push_cast
    ring
  have hsq : (1 : ℝ) ≤ t ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one ht 2
  have hden : 0 < (b : ℝ) ^ 2 * t ^ 2 := by positivity
  refine ⟨t ^ 2 + 1, ⟨by linarith, by nlinarith⟩, ⟨(div_le_iff₀ hb_pos).2 ?_, le_rfl⟩, ?_⟩
  · nlinarith only [hb_sq]
  · rw [hscale]
    refine ⟨(le_div_iff₀ hden).2 ?_, (div_le_iff₀ hden).2 ?_⟩
    · calc
        1 / (b : ℝ) * ((b : ℝ) ^ 2 * t ^ 2) = (b : ℝ) * t ^ 2 := by
          field_simp
        _ ≤ (b : ℝ) * (t ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hb_pos.le
    · apply mul_le_mul_of_nonneg_left _ hb_pos.le
      calc
        t ^ 2 + 1 ≤ 2 * t ^ 2 := by linarith
        _ ≤ (b : ℝ) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hb_sq (sq_nonneg t)

/-- The log width of a reachable square gap is at most `2 / b^50` times the excess. -/
theorem log_width_bounds {b m n : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hindex : m * b ^ 49 ≤ n) :
    2 * Real.log (1 + 1 / (n : ℝ)) ≤ (2 / (b : ℝ) ^ 50) * ((b : ℝ) / m) ∧
      (2 / (b : ℝ) ^ 50) * ((b : ℝ) / m) < (b : ℝ) / m := by
  have hb_two : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : 0 < (b : ℝ) := by linarith
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from by omega)
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from by omega)
  have hindex_real : (m : ℝ) * (b : ℝ) ^ 49 ≤ n := by exact_mod_cast hindex
  have hrecip := one_div_le_one_div_of_le (by positivity) hindex_real
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity)
  constructor
  · calc
      2 * Real.log (1 + 1 / (n : ℝ)) ≤ 2 * (1 / (n : ℝ)) := by linarith
      _ ≤ 2 * (1 / ((m : ℝ) * (b : ℝ) ^ 49)) := mul_le_mul_of_nonneg_left hrecip (by norm_num)
      _ = (2 / (b : ℝ) ^ 50) * ((b : ℝ) / m) := by
        rw [pow_succ (b : ℝ) 49]
        field_simp
  · have hpow : (2 : ℝ) < (b : ℝ) ^ 50 := by
      calc
        (2 : ℝ) < (2 : ℝ) ^ 50 := by norm_num
        _ ≤ (b : ℝ) ^ 50 := pow_le_pow_left₀ (by norm_num) hb_two _
    have hratio : 2 / (b : ℝ) ^ 50 < 1 := (div_lt_one (by positivity)).2 hpow
    simpa only [one_mul] using mul_lt_mul_of_pos_right hratio (show 0 < (b : ℝ) / m by positivity)

/-- Open windows of the same width are disjoint when their shifts are spaced by that width. -/
theorem pairwiseDisjoint_log_windows {ι : Type*} {S : Finset ι} {shift : ι → ℝ}
    {lo hi : ℝ}
    (hspace : (S : Set ι).Pairwise (fun i j ↦ hi - lo ≤ |shift i - shift j|)) :
    (S : Set ι).PairwiseDisjoint (fun i ↦ Ioo (shift i + lo) (shift i + hi)) := by
  intro i hi_mem j hj_mem hij
  have h : hi - lo ≤ |shift i - shift j| := hspace hi_mem hj_mem hij
  apply Set.disjoint_left.mpr
  intro x hx_i hx_j
  rcases le_total (shift i) (shift j) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
    linarith [hx_i.2, hx_j.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
    linarith [hx_j.2, hx_i.1]

/-- Disjoint windows that each capture at least `a` of `L` consume at least `S.card * a`. -/
theorem card_mul_le_log_of_disjoint_windows {ι : Type*} {S : Finset ι}
    {L : Set ℝ} {W : ι → Set ℝ} {a q : ℝ}
    (hL : MeasurableSet L) (hfinite : volume L ≠ ⊤)
    (hlog : (volume L).toReal = Real.log q)
    (hW : ∀ i ∈ S, MeasurableSet (W i))
    (hdisj : (S : Set ι).PairwiseDisjoint W)
    (hmass : ∀ i ∈ S, a ≤ (volume (L ∩ W i)).toReal) :
    (S.card : ℝ) * a ≤ Real.log q := by
  have hdisj' := hdisj.mono (g := fun i ↦ L ∩ W i) (fun _ ↦ inter_subset_right)
  have hadd : volume (⋃ i ∈ S, L ∩ W i) = ∑ i ∈ S, volume (L ∩ W i) :=
    measure_biUnion_finset hdisj' (fun i hi ↦ hL.inter (hW i hi))
  have hsub : (⋃ i ∈ S, L ∩ W i) ⊆ L := iUnion₂_subset fun _ _ ↦ inter_subset_left
  have hne (i : ι) : volume (L ∩ W i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (measure_mono inter_subset_left)
  calc
    (S.card : ℝ) * a = ∑ _i ∈ S, a := by simp
    _ ≤ ∑ i ∈ S, (volume (L ∩ W i)).toReal := Finset.sum_le_sum hmass
    _ = (volume (⋃ i ∈ S, L ∩ W i)).toReal := by rw [hadd, ENNReal.toReal_sum (fun i _ ↦ hne i)]
    _ ≤ Real.log q := hlog ▸ ENNReal.toReal_mono hfinite (measure_mono hsub)

end LegendreConjecture.TensorScale

/-- info: 'LegendreConjecture.TensorScale.index_ge_of_scaled_mem' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.TensorScale.index_ge_of_scaled_mem

/-- info: 'LegendreConjecture.TensorScale.threshold_reachable' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.TensorScale.threshold_reachable

/-- info: 'LegendreConjecture.TensorScale.log_width_bounds' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.TensorScale.log_width_bounds

/-- info: 'LegendreConjecture.TensorScale.pairwiseDisjoint_log_windows' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.TensorScale.pairwiseDisjoint_log_windows

/-- info: 'LegendreConjecture.TensorScale.card_mul_le_log_of_disjoint_windows' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.TensorScale.card_mul_le_log_of_disjoint_windows
