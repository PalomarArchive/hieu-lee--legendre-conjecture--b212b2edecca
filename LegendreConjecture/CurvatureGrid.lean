module

public import LegendreConjecture.PairCutoff
public import Mathlib.Data.Int.Interval

import all LegendreConjecture.PairCutoff
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sampled pair-cutoff weight and its squared cost on the integer grid. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset Real MeasureTheory intervalIntegral

/-- The pair cutoff in grid coordinates, extended by its endpoint values. -/
@[expose] noncomputable def gridWeight (b x : ℝ) : ℝ :=
  pairWeight b (2 * π * max 0 (min b x))

/-- The integer grid through the right endpoint with `L` extra sites on the left. -/
@[expose] noncomputable def gridRange (b : ℝ) (L : ℕ) : Finset ℤ :=
  Finset.Icc (-(L : ℤ)) ⌊b⌋

/-- The squared integral of the grid weight on the unit interval. -/
@[expose] noncomputable def gridConstant : ℝ := 1 / 3 + 5 / (8 * π ^ 2)

private theorem antitone_pairWeight {b : ℝ} (hb : 0 < b) : Antitone (pairWeight b) := by
  intro x y hxy
  have hdiv := div_le_div_of_nonneg_right hxy hb.le
  have hsin := (le_abs_self (sin (y / b) - sin (x / b))).trans
    (abs_sin_sub_sin_le (y / b) (x / b))
  rw [abs_of_nonneg (sub_nonneg.mpr hdiv)] at hsin
  unfold pairWeight
  exact div_le_div_of_nonneg_right (by linarith only [hsin]) (by positivity)

private theorem pairWeight_right {b : ℝ} (hb : 0 < b) : pairWeight b (2 * π * b) = 0 := by
  simp [pairWeight, hb.ne']

theorem gridWeight_mem {b : ℝ} (hb : 0 < b) (x : ℝ) : gridWeight b x ∈ Set.Icc (0 : ℝ) 1 := by
  have hpi : 0 ≤ 2 * π := by positivity
  have hlo := mul_nonneg hpi (le_max_left 0 (min b x))
  have hhi := mul_le_mul_of_nonneg_left (max_le hb.le (min_le_left b x)) hpi
  refine ⟨?_, ?_⟩
  · simpa only [pairWeight_right hb, gridWeight] using antitone_pairWeight hb hhi
  · have h := antitone_pairWeight hb hlo
    simpa only [pairWeight, zero_div, sub_zero, sin_zero, add_zero,
      div_self (show 2 * π ≠ 0 by positivity), gridWeight] using h

theorem gridWeight_lipschitz {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    |gridWeight b x - gridWeight b y| ≤ 2 * |x - y| / b := by
  let u := max 0 (min b x)
  let v := max 0 (min b y)
  let p := 2 * π * u / b
  let q := 2 * π * v / b
  have hpi : 0 < 2 * π := by positivity
  have huv : |u - v| ≤ |x - y| := by
    calc
      _ ≤ |min b x - min b y| := by
        dsimp only [u, v]
        rw [max_comm 0 (min b x), max_comm 0 (min b y)]
        exact abs_max_sub_max_le_abs _ _ _
      _ ≤ _ := by
        simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] using
          abs_min_sub_min_le_max b x b y
  have hdiff : gridWeight b x - gridWeight b y = ((sin p - sin q) - (p - q)) / (2 * π) := by
    change (2 * π - p + sin p) / (2 * π) - (2 * π - q + sin q) / (2 * π) = _
    ring
  rw [hdiff, abs_div, abs_of_pos hpi]
  calc
    _ ≤ 2 * |p - q| / (2 * π) := by
      apply div_le_div_of_nonneg_right _ hpi.le
      linarith only [abs_sub (sin p - sin q) (p - q), abs_sin_sub_sin_le p q]
    _ = 2 * |u - v| / b := by
      simp only [p, q, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hb]
      field_simp
    _ ≤ 2 * |x - y| / b := div_le_div_of_nonneg_right (by linarith only [huv]) hb.le

theorem gridWeight_zero {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) : gridWeight b x = 0 := by
  simpa only [gridWeight, min_eq_left hx, max_eq_right hb.le] using pairWeight_right hb

private theorem antitone_gridWeight_sq {b : ℝ} (hb : 0 < b) :
    Antitone (fun x ↦ gridWeight b x ^ 2) := by
  intro x y hxy
  apply pow_le_pow_left₀ (gridWeight_mem hb y).1 _ 2
  exact antitone_pairWeight hb <|
    mul_le_mul_of_nonneg_left (max_le_max_left _ (min_le_min_left _ hxy)) (by positivity)

private theorem integral_gridWeight_sq {b : ℝ} (hb : 0 < b) :
    (∫ x in (0 : ℝ)..b, gridWeight b x ^ 2) = gridConstant * b := by
  calc
    _ = ∫ x in (0 : ℝ)..b, (fun y ↦ pairWeight b y ^ 2) (2 * π * x) := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le hb.le] at hx
      simp [gridWeight, min_eq_right hx.2, max_eq_right hx.1]
    _ = (2 * π)⁻¹ • ∫ x in 2 * π * (0 : ℝ)..2 * π * b, pairWeight b x ^ 2 :=
      integral_comp_mul_left (fun y ↦ pairWeight b y ^ 2) (by positivity)
    _ = _ := by
      rw [mul_zero, smul_eq_mul, integral_pairWeight_sq hb, gridConstant]
      field_simp
      ring

/-- The nonpositive sites cost at most `L + 1`; positive sites are bounded by the integral. -/
theorem gridWeight_sq_sum {b : ℝ} (hb : 0 < b) (L : ℕ) :
    (∑ k ∈ gridRange b L, gridWeight b k ^ 2) ≤ gridConstant * b + L + 1 := by
  have hfloor : 0 ≤ ⌊b⌋ := Int.floor_nonneg.mpr hb.le
  have hneg : -(L : ℤ) ≤ 0 := neg_nonpos.mpr (Int.natCast_nonneg L)
  have hsplit : gridRange b L = Icc (-(L : ℤ)) 0 ∪ Ioc 0 ⌊b⌋ := by
    apply Finset.coe_injective
    rw [gridRange, coe_union, coe_Icc, coe_Ioc, coe_Icc,
      Set.Icc_union_Ioc_eq_Icc hneg hfloor]
  have hdisj : Disjoint (Icc (-(L : ℤ)) 0) (Ioc 0 ⌊b⌋) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact (not_lt_of_ge (mem_Icc.mp hk).2) (mem_Ioc.mp hk').1
  have hleft : (∑ k ∈ Icc (-(L : ℤ)) 0, gridWeight b k ^ 2) ≤ (L : ℝ) + 1 := by
    calc
      _ ≤ ∑ _k ∈ Icc (-(L : ℤ)) 0, (1 : ℝ) :=
        sum_le_sum fun k _ ↦ by
          simpa only [one_pow] using
            pow_le_pow_left₀ (gridWeight_mem hb k).1 (gridWeight_mem hb k).2 2
      _ = _ := by
        have hcard : (Icc (-(L : ℤ)) 0).card = L + 1 := by rw [Int.card_Icc]; omega
        simp [hcard]
  let f (x : ℝ) := gridWeight b x ^ 2
  let n := ⌊b⌋.toNat
  have hn : (n : ℝ) = (⌊b⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfloor
  have hnle : (n : ℝ) ≤ b := hn.le.trans (Int.floor_le b)
  have hf : Continuous f := ((continuous_pairWeight b).comp
    (continuous_const.mul (continuous_const.max (continuous_const.min continuous_id)))).pow 2
  have hunit (k : ℕ) : f ((k : ℝ) + 1) ≤ ∫ x in (k : ℝ)..(k : ℝ) + 1, f x := by
    have hconst : (∫ _x in (k : ℝ)..(k : ℝ) + 1, f ((k : ℝ) + 1)) = f ((k : ℝ) + 1) := by
      simp
    rw [← hconst]
    exact integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) fun _ hx ↦ antitone_gridWeight_sq hb hx.2
  have hright : (∑ k ∈ Ioc 0 ⌊b⌋, f k) ≤ gridConstant * b := by
    simp only [Int.Ioc_eq_finset_map, sub_zero, sum_map, Function.Embedding.trans_apply,
      Nat.castEmbedding_apply, zero_add, addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast,
      Int.cast_one, add_comm (1 : ℝ)]
    change (∑ k ∈ range n, f ((k : ℝ) + 1)) ≤ _
    calc
      _ ≤ ∑ k ∈ range n, ∫ x in (k : ℝ)..(k : ℝ) + 1, f x := sum_le_sum fun k _ ↦ hunit k
      _ = ∫ x in (0 : ℝ)..(n : ℝ), f x := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
          (sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ)) (n := n)
            fun _ _ ↦ hf.intervalIntegrable _ _)
      _ ≤ ∫ x in (0 : ℝ)..b, f x := by
        rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 n)
          (hf.intervalIntegrable n b)]
        exact le_add_of_nonneg_right (integral_nonneg_of_forall hnle fun x ↦ sq_nonneg _)
      _ = _ := integral_gridWeight_sq hb
  rw [hsplit, sum_union hdisj]
  linarith only [hleft, hright]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.gridWeight_sq_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.gridWeight_sq_sum
