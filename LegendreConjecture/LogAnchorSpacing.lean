module

public import LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace LegendreConjecture.OneSidedZeros

private theorem squareCenter_pos (n : ℕ) : 0 < squareCenter n := by
  unfold squareCenter
  positivity

private theorem squareCenter_monotone : Monotone squareCenter := by
  intro n m hnm
  have hle : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  unfold squareCenter
  exact add_le_add (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg n) hle 2) hle) le_rfl

/-- Anchors for `N ≤ n < 2 * N`, together with their unit right extensions, lie in a
logarithmic interval of length four. -/
theorem log_anchor_location {N n : ℕ} (hN : 1 ≤ N) (hn : n ∈ Finset.Ico N (2 * N)) :
    Real.log (squareCenter N) ≤ Real.log (squareCenter n) ∧
      Real.log (squareCenter n) + 1 ≤ Real.log (squareCenter N) + 4 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
  refine ⟨Real.log_le_log (squareCenter_pos N) (squareCenter_monotone hlo), ?_⟩
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hcenter : squareCenter n ≤ 4 * squareCenter N := calc
    squareCenter n ≤ squareCenter (2 * N) := squareCenter_monotone hhi.le
    _ ≤ 4 * squareCenter N := by
      simp only [squareCenter, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith only [hN']
  have hratio : squareCenter n / squareCenter N ≤ 4 :=
    (div_le_iff₀ (squareCenter_pos N)).2 hcenter
  have hlog := Real.log_le_sub_one_of_pos (div_pos (squareCenter_pos n) (squareCenter_pos N))
  rw [Real.log_div (squareCenter_pos n).ne' (squareCenter_pos N).ne'] at hlog
  linarith only [hlog, hratio]

private theorem log_anchor_spacing_of_lt {N n m : ℕ} (hN : 1 ≤ N) (hn : N ≤ n)
    (hm : m < 2 * N) (hnm : n < m) :
    1 / (4 * (N : ℝ)) ≤ Real.log (squareCenter m) - Real.log (squareCenter n) := by
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith only [hN']
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hstep : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnm
  have hgap : 2 * (N : ℝ) ≤ squareCenter m - squareCenter n := by
    have hprod := mul_le_mul_of_nonneg_right
      (show 1 ≤ (m : ℝ) - n by linarith only [hstep])
      (show 0 ≤ (m : ℝ) + n by positivity)
    unfold squareCenter
    nlinarith only [hn', hstep, hprod]
  have hcenter : squareCenter m ≤ 8 * (N : ℝ) ^ 2 := calc
    squareCenter m ≤ squareCenter (2 * N) := squareCenter_monotone hm.le
    _ ≤ 8 * (N : ℝ) ^ 2 := by
      simp only [squareCenter, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith only [hN', mul_nonneg (sub_nonneg.mpr hN') hNpos.le]
  have hlog := Real.log_le_sub_one_of_pos (div_pos (squareCenter_pos n) (squareCenter_pos m))
  rw [Real.log_div (squareCenter_pos n).ne' (squareCenter_pos m).ne'] at hlog
  calc
    1 / (4 * (N : ℝ)) = (2 * (N : ℝ)) / (8 * (N : ℝ) ^ 2) := by
      field_simp
      ring
    _ ≤ (2 * (N : ℝ)) / squareCenter m :=
      div_le_div_of_nonneg_left (by positivity) (squareCenter_pos m) hcenter
    _ ≤ (squareCenter m - squareCenter n) / squareCenter m :=
      div_le_div_of_nonneg_right hgap (squareCenter_pos m).le
    _ ≤ Real.log (squareCenter m) - Real.log (squareCenter n) := by
      rw [sub_div, div_self (squareCenter_pos m).ne']
      linarith only [hlog]

/-- Distinct square-center anchors in `N ≤ n < 2 * N` have logarithmic separation at
least `1 / (4 * N)`. -/
theorem log_anchor_spacing {N n m : ℕ} (hN : 1 ≤ N) (hn : n ∈ Finset.Ico N (2 * N))
    (hm : m ∈ Finset.Ico N (2 * N)) (hne : n ≠ m) :
    1 / (4 * (N : ℝ)) ≤ |Real.log (squareCenter n) - Real.log (squareCenter m)| := by
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ico.mp hn
  obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_sub_comm]
    exact (log_anchor_spacing_of_lt hN hnlo hmhi hlt).trans (le_abs_self _)
  · exact (log_anchor_spacing_of_lt hN hmlo hnhi hgt).trans (le_abs_self _)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.log_anchor_location' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.log_anchor_location

/-- info: 'LegendreConjecture.OneSidedZeros.log_anchor_spacing' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.log_anchor_spacing
