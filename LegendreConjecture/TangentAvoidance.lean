module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! A choice of tangent circle uniformly separated from a finite set of poles. -/

public section

namespace LegendreConjecture.OneSidedZeros

private theorem exists_separated_radius (S : Finset ℂ) (t : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ R ∈ Set.Icc r (2 * r), ∀ p ∈ S, r / (3 * ((S.card : ℝ) + 1)) ≤ |R - t p| := by
  classical
  let d := r / (3 * ((S.card : ℝ) + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  let grid (i : Fin (S.card + 1)) : ℝ := r + (i.val : ℝ) * (3 * d)
  have hgood : ∃ i, ∀ p ∈ S, d ≤ |grid i - t p| := by
    by_contra h
    push Not at h
    have hbad (i : Fin (S.card + 1)) : ∃ p : S, |grid i - t p| < d := by
      obtain ⟨p, hp, hpclose⟩ := h i
      exact ⟨⟨p, hp⟩, hpclose⟩
    choose bad hbad using hbad
    have hinj : Function.Injective bad := by
      intro i j hij
      have hi := hbad i
      have hj := hbad j
      rw [hij] at hi
      have hgap : |grid i - grid j| < 2 * d := by
        have htriangle := abs_sub_le (grid i) (t (bad j)) (grid j)
        rw [abs_sub_comm (t (bad j)) (grid j)] at htriangle
        linarith
      have hstep : 0 < 3 * d := by positivity
      rw [show grid i - grid j = ((i.val : ℝ) - j.val) * (3 * d) by dsimp [grid]; ring,
        abs_mul, abs_of_pos hstep] at hgap
      have hunit : |(i.val : ℝ) - j.val| < 1 :=
        (mul_lt_mul_iff_right₀ hstep).mp (by linarith)
      obtain ⟨hl, hu⟩ := abs_lt.mp hunit
      have hij' : i.val < j.val + 1 := by exact_mod_cast (show (i.val : ℝ) < j.val + 1 by linarith)
      have hji' : j.val < i.val + 1 := by exact_mod_cast (show (j.val : ℝ) < i.val + 1 by linarith)
      exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective bad hinj
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  obtain ⟨i, hi⟩ := hgood
  refine ⟨grid i, ⟨le_add_of_nonneg_right (by positivity), ?_⟩, hi⟩
  have hi' : (i.val : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast i.isLt.le
  have hspan : ((S.card : ℝ) + 1) * (3 * d) = r := by
    dsimp [d]
    field_simp
  calc
    grid i ≤ r + ((S.card : ℝ) + 1) * (3 * d) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ 3 * d)) r
    _ = 2 * r := by rw [hspan]; ring

/-- Some tangent circle with radius in `[r, 2r]` stays quantitatively away from every pole. -/
theorem tangent_avoidance (S : Finset ℂ) (hS : ∀ p ∈ S, p.re ≤ 1) {r : ℝ} (hr : 2 ≤ r) :
    ∃ R ∈ Set.Icc r (2 * r), ∀ z ∈ Metric.sphere (2 - (R : ℂ)) R, ∀ p ∈ S,
      1 / (100 * ((S.card : ℝ) + 1)) ≤ ‖z - p‖ := by
  let t (p : ℂ) := ‖p - 2‖ ^ 2 / (2 * (2 - p.re))
  obtain ⟨R, hR, hsep⟩ := exists_separated_radius S t (show 0 < r by linarith)
  refine ⟨R, hR, ?_⟩
  intro z hz p hp
  let c : ℂ := 2 - (R : ℂ)
  have hz' : ‖z - c‖ = R := by simpa only [c, Complex.dist_eq] using Metric.mem_sphere.mp hz
  have hfactor : 2 ≤ 2 * (2 - p.re) := by linarith [hS p hp]
  have ht : 2 * (2 - p.re) * t p = ‖p - 2‖ ^ 2 := by
    dsimp [t]
    field_simp [show 2 - p.re ≠ 0 by linarith]
  have hidentity : ‖p - c‖ ^ 2 - R ^ 2 = 2 * (2 - p.re) * (t p - R) := by
    rw [mul_sub, ht]
    norm_num [c, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hlower : 2 * (r / (3 * ((S.card : ℝ) + 1))) ≤ |‖p - c‖ ^ 2 - R ^ 2| := by
    rw [hidentity, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (2 - p.re)), abs_sub_comm]
    exact mul_le_mul hfactor (hsep p hp) (by positivity) (by linarith)
  by_contra hdist
  have hsmall := lt_of_not_ge hdist
  let n : ℝ := (S.card : ℝ) + 1
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hunit : 1 / (100 * n) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hreverse : |‖p - c‖ - R| ≤ ‖z - p‖ := by
    simpa only [hz', sub_sub_sub_cancel_right, norm_sub_rev p z] using
      abs_norm_sub_norm_le (p - c) (z - c)
  have hsum : ‖p - c‖ + R ≤ 4 * r + 1 := by
    linarith [le_abs_self (‖p - c‖ - R), hR.2, hsmall.trans_le hunit]
  have hupper : |‖p - c‖ ^ 2 - R ^ 2| ≤ (4 * r + 1) * ‖z - p‖ := by
    rw [show ‖p - c‖ ^ 2 - R ^ 2 = (‖p - c‖ + R) * (‖p - c‖ - R) by ring,
      abs_mul, abs_of_nonneg (by linarith [norm_nonneg (p - c), hR.1] : 0 ≤ ‖p - c‖ + R)]
    exact mul_le_mul hsum hreverse (abs_nonneg _) (by linarith)
  have hcomparison : (4 * r + 1) * (1 / (100 * n)) ≤ 2 * (r / (3 * n)) := by
    calc
      (4 * r + 1) * (1 / (100 * n)) = ((4 * r + 1) / 100) / n := by
        rw [mul_one_div, div_mul_eq_div_div]
      _ ≤ (2 * r / 3) / n := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (r / (3 * n)) := by simp only [div_mul_eq_div_div, mul_div_assoc]
  exact (not_lt_of_ge (hlower.trans hupper))
    ((mul_lt_mul_of_pos_left hsmall (by linarith : 0 < 4 * r + 1)).trans_le hcomparison)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.tangent_avoidance' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.tangent_avoidance
