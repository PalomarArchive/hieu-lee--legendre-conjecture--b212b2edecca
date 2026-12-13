module

public import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power gap for three spaced integers
-/

public section

namespace LegendreConjecture.RowGeometry

/-- The gap between the middle power and the weighted product of the two outer powers
is positive and bounded quadratically in the spacing parameter. -/
theorem spacing_gap {x p q r : ℕ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    let d := p + q
    let y := x + p * r
    let z := x + d * r
    x ^ q * z ^ p < y ^ d ∧ Nat.dist (y ^ d) (x ^ q * z ^ p) ≤ p * q * d * r ^ 2 * z ^ (d - 2) := by
  intro d y z
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hy : (y : ℝ) = x + (p : ℝ) * r := by simp [y]
  have hz : (z : ℝ) = y + (q : ℝ) * r := by
    simp only [z, y, d, Nat.cast_add, Nat.cast_mul]
    ring
  let C : ℝ := (p : ℝ) * q * d
  have hC : 0 < C := by
    simp only [C, d, Nat.cast_add]
    positivity
  let F (t : ℝ) := ((y : ℝ) - p * t) ^ q * ((y : ℝ) + q * t) ^ p
  let F' (t : ℝ) := -(C * t * (((y : ℝ) - p * t) ^ (q - 1) * ((y : ℝ) + q * t) ^ (p - 1)))
  have hF (t : ℝ) : HasDerivAt F (F' t) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ (y : ℝ) - p * s) (-(p : ℝ)) t := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id t).const_mul (p : ℝ)).const_sub (y : ℝ)
    have hb : HasDerivAt (fun s : ℝ ↦ (y : ℝ) + q * s) (q : ℝ) t := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id t).const_mul (q : ℝ)).const_add (y : ℝ)
    have ha_pow : ((y : ℝ) - p * t) ^ q = ((y : ℝ) - p * t) ^ (q - 1) * ((y : ℝ) - p * t) := by
      rw [← pow_succ, show q - 1 + 1 = q by omega]
    have hb_pow : ((y : ℝ) + q * t) ^ p = ((y : ℝ) + q * t) ^ (p - 1) * ((y : ℝ) + q * t) := by
      rw [← pow_succ, show p - 1 + 1 = p by omega]
    convert (ha.fun_pow q).mul (hb.fun_pow p) using 1
    simp only [F', C, d, Nat.cast_add, ha_pow, hb_pow]
    ring
  have hF0 : F 0 = (y : ℝ) ^ d := by simp [F, d, pow_add, mul_comm]
  have hFr : F r = (x : ℝ) ^ q * (z : ℝ) ^ p := by
    dsimp only [F]
    rw [show (y : ℝ) - (p : ℝ) * r = x by rw [hy, add_sub_cancel_right], ← hz]
  obtain ⟨t, ⟨ht0, htr⟩, hmean⟩ := exists_hasDerivAt_eq_slope F F' hrR
    (fun s _ ↦ (hF s).continuousAt.continuousWithinAt) (fun s _ ↦ hF s)
  rw [sub_zero, eq_div_iff hrR.ne'] at hmean
  have hgap : (y : ℝ) ^ d - (x : ℝ) ^ q * (z : ℝ) ^ p =
      C * (t * r) * (((y : ℝ) - p * t) ^ (q - 1) * ((y : ℝ) + q * t) ^ (p - 1)) := by
    rw [← hF0, ← hFr, ← neg_sub (F r), ← hmean]
    dsimp only [F']
    ring
  have ha_pos : 0 < (y : ℝ) - p * t := by
    rw [hy]
    linarith only [hxR, mul_le_mul_of_nonneg_left htr.le hpR.le]
  have hb_pos : 0 < (y : ℝ) + q * t := by rw [hy]; positivity
  have hlt : x ^ q * z ^ p < y ^ d := by
    have hltR : (x : ℝ) ^ q * (z : ℝ) ^ p < (y : ℝ) ^ d := by
      apply sub_pos.mp
      rw [hgap]
      positivity
    exact_mod_cast hltR
  have ha_le : (y : ℝ) - p * t ≤ (z : ℝ) := by
    rw [hz]
    linarith only [mul_nonneg hpR.le ht0.le, mul_nonneg hqR.le hrR.le]
  have hb_le : (y : ℝ) + q * t ≤ (z : ℝ) := by
    rw [hz]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htr.le hqR.le)
  have hexp : q - 1 + (p - 1) = d - 2 := by dsimp only [d]; omega
  have hpowers : ((y : ℝ) - p * t) ^ (q - 1) * ((y : ℝ) + q * t) ^ (p - 1) ≤
      (z : ℝ) ^ (d - 2) := by
    rw [← hexp, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ ha_pos.le ha_le _) (pow_le_pow_left₀ hb_pos.le hb_le _)
      (by positivity) (by positivity)
  have hbound : (y : ℝ) ^ d - (x : ℝ) ^ q * (z : ℝ) ^ p ≤ C * (r : ℝ) ^ 2 * (z : ℝ) ^ (d - 2) := by
    rw [hgap, pow_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htr.le hrR.le) hC.le)
      hpowers (by positivity) (by positivity)
  refine ⟨hlt, ?_⟩
  rw [Nat.dist_eq_sub_of_le_right hlt.le]
  apply (Nat.cast_le (α := ℝ)).mp
  simpa only [C, Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_pow] using hbound

end LegendreConjecture.RowGeometry

/-- info: 'LegendreConjecture.RowGeometry.spacing_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.RowGeometry.spacing_gap
