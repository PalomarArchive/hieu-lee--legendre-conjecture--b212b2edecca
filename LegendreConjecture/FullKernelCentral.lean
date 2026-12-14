module

public import LegendreConjecture.KernelContinuity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A Taylor-series certificate for the integral of the full kernel on `[0, 1]`. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Finset MeasureTheory Real Set

private def coefficient (p : ℝ) (k : ℕ) : ℝ :=
  2 * (2 * p) ^ (2 * k) / (Nat.factorial (2 * k + 2) : ℝ)

private def geometric (x : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (x ^ 2) ^ j

private def term (x : ℝ) (k : ℕ) : ℝ :=
  (-1) ^ (k + 1) * (coefficient π k * geometric x k)

private theorem hasSum_normalizedCos {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * coefficient π k * (x ^ 2) ^ k)
      ((1 - cos (2 * π * x)) / (2 * π ^ 2 * x ^ 2)) := by
  let f (n : ℕ) : ℝ := (-1) ^ n * (2 * π * x) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)
  have hcos : HasSum f (cos (2 * π * x)) := hasSum_cos _
  have htail : HasSum (fun k : ℕ ↦ f (k + 1)) (cos (2 * π * x) - 1) := by
    simpa [f, sum_range_one] using (hasSum_nat_add_iff' 1).2 hcos
  convert htail.mul_left (-2 / (2 * π * x) ^ 2) using 1
  · funext k
    dsimp [f, coefficient]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add (2 * π * x), pow_succ (-1 : ℝ),
      mul_pow (2 * π) x, ← pow_mul x]
    field_simp [hx, pi_ne_zero]
    ring
  · field_simp [hx, pi_ne_zero]
    ring

/-- Subtract the normalized cosine series at `1` before dividing by `1 - x²`. -/
private theorem hasSum_term {x : ℝ} (hx : x ≠ 0) (hs : x ^ 2 ≠ 1) :
    HasSum (term x) (fullKernel x) := by
  have h := ((hasSum_normalizedCos hx).sub (hasSum_normalizedCos one_ne_zero)).div_const
    (1 - x ^ 2)
  have hdiv : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hs.symm
  convert h using 1
  · funext k
    have hgeom := geom_sum_mul_neg (x ^ 2) k
    dsimp [term, geometric]
    simp only [one_pow, mul_one]
    apply (eq_div_iff hdiv).2
    rw [mul_assoc ((-1 : ℝ) ^ (k + 1)), mul_assoc (coefficient π k), hgeom,
      pow_succ (-1 : ℝ)]
    ring
  · rw [show fullKernel x = _ from integral_oneSidedKernel_eq_of_ne hx hs]
    simp only [mul_one, cos_two_pi, sub_self, zero_div, sub_zero]
    rw [div_div]

private theorem coefficient_nonneg (k : ℕ) : 0 ≤ coefficient π k := by
  unfold coefficient
  positivity

private theorem geometric_nonneg (x : ℝ) (k : ℕ) : 0 ≤ geometric x k :=
  sum_nonneg fun _ _ ↦ pow_nonneg (sq_nonneg x) _

private theorem two_mul_coefficient_succ_le {k : ℕ} (hk : 12 ≤ k) :
    2 * coefficient π (k + 1) ≤ coefficient π k := by
  have hf (n : ℕ) : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hrec : ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 4)) * coefficient π (k + 1) =
      (2 * π) ^ 2 * coefficient π k := by
    unfold coefficient
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add (2 * π),
      show 2 * k + 2 + 2 = (2 * k + 2 + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ (2 * k + 2)]
    push_cast
    field_simp [hf]
    ring
  have hkR : (12 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : 128 ≤ (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 4) := by
    calc
      128 ≤ (27 : ℝ) * 28 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  have hp : (2 * π) ^ 2 ≤ 64 := by
    calc
      (2 * π) ^ 2 ≤ (8 : ℝ) ^ 2 := by gcongr; linarith [pi_lt_four]
      _ = _ := by norm_num
  have h₁ := mul_le_mul_of_nonneg_right hb (coefficient_nonneg (k + 1))
  have h₂ := mul_le_mul_of_nonneg_right hp (coefficient_nonneg k)
  have hle := h₁.trans (hrec.trans_le h₂)
  linarith only [hle]

private theorem geometric_succ_le {x : ℝ} (hx : x ^ 2 ≤ 1) {k : ℕ} (hk : 0 < k) :
    geometric x (k + 1) ≤ 2 * geometric x k := by
  have h₁ : 1 ≤ geometric x k := by
    calc
      1 = (x ^ 2) ^ (0 : ℕ) := (pow_zero _).symm
      _ ≤ geometric x k :=
        single_le_sum (f := fun j : ℕ ↦ (x ^ 2) ^ j)
          (fun j _ ↦ pow_nonneg (sq_nonneg x) j) (mem_range.mpr hk)
  have h₂ : (x ^ 2) ^ k ≤ 1 := pow_le_one₀ (sq_nonneg x) hx
  rw [geometric, sum_range_succ, ← geometric]
  linarith

private theorem fullKernel_le_polynomial {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    fullKernel x ≤ ∑ k ∈ range 12, term x k := by
  have hs : x ^ 2 < 1 := by
    simpa using (pow_lt_pow_left₀ hx.2 hx.1.le (by decide : 2 ≠ 0))
  have h := hasSum_term hx.1.ne' hs.ne
  have htail := (hasSum_nat_add_iff' 12).2 h
  have ha : Antitone (fun k : ℕ ↦ coefficient π (k + 12) * geometric x (k + 12)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    rw [show k + 1 + 12 = (k + 12) + 1 by omega]
    calc
      _ ≤ coefficient π (k + 12 + 1) * (2 * geometric x (k + 12)) :=
        mul_le_mul_of_nonneg_left (geometric_succ_le hs.le (by omega)) (coefficient_nonneg _)
      _ = (2 * coefficient π (k + 12 + 1)) * geometric x (k + 12) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (two_mul_coefficient_succ_le (by omega))
        (geometric_nonneg _ _)
  have hn : HasSum
      (fun k : ℕ ↦ (-1) ^ k * (coefficient π (k + 12) * geometric x (k + 12)))
      ((∑ k ∈ range 12, term x k) - fullKernel x) := by
    convert htail.neg using 1
    · funext k
      dsimp [term]
      rw [show k + 12 + 1 = k + 13 by omega, pow_add (-1 : ℝ)]
      norm_num
    · ring
  have hnonneg : 0 ≤ (∑ k ∈ range 12, term x k) - fullKernel x := by
    simpa using ha.alternating_series_le_tendsto hn.tendsto_sum_nat 0
  exact sub_nonneg.mp hnonneg

private def moment (k : ℕ) : ℝ :=
  ∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1)

private theorem continuous_geometric (k : ℕ) : Continuous (fun x ↦ geometric x k) :=
  continuous_finsetSum _ fun j _ ↦ (continuous_id.pow 2).pow j

private theorem continuous_term (k : ℕ) : Continuous (fun x ↦ term x k) :=
  continuous_const.mul (continuous_const.mul (continuous_geometric k))

private theorem integral_term (k : ℕ) :
    (∫ x in (0 : ℝ)..1, term x k) = (-1) ^ (k + 1) * (coefficient π k * moment k) := by
  unfold term geometric moment
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun j (x : ℝ) ↦ (x ^ 2) ^ j)
      (fun j _ ↦ ((continuous_id.pow 2).pow j).intervalIntegrable _ _)]
  congr 2
  apply sum_congr rfl
  intro j _
  simp [← pow_mul]

private theorem coefficient_mono {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) (k : ℕ) :
    coefficient p k ≤ coefficient q k := by
  unfold coefficient
  gcongr

private def endpoint (k : ℕ) : ℝ :=
  if k % 2 = 0 then 31415926535 / 10000000000 else 31415926536 / 10000000000

private theorem term_integral_le_endpoint (k : ℕ) :
    (-1) ^ (k + 1) * (coefficient π k * moment k) ≤
      (-1) ^ (k + 1) * (coefficient (endpoint k) k * moment k) := by
  have hm : 0 ≤ moment k := sum_nonneg fun _ _ ↦ by positivity
  rcases Nat.even_or_odd k with he | ho
  · rw [endpoint, ite_eq_left (Nat.even_iff.mp he), pow_succ (-1 : ℝ), he.neg_one_pow]
    simp only [one_mul, neg_one_mul, neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_right _ hm
    exact coefficient_mono (by norm_num) (by linarith only [pi_gt_d20]) k
  · have hmod : k % 2 ≠ 0 := by
      have := Nat.odd_iff.mp ho
      omega
    rw [endpoint, ite_eq_right hmod, pow_succ (-1 : ℝ), ho.neg_one_pow]
    simp only [neg_mul_neg, one_mul]
    apply mul_le_mul_of_nonneg_right _ hm
    exact coefficient_mono pi_pos.le (by linarith only [pi_lt_d20]) k

private theorem numeric_certificate :
    (∑ k ∈ range 12, (-1) ^ (k + 1) * (coefficient (endpoint k) k * moment k)) ≤
      (1 / 2 : ℝ) + (99162 / 1000000 : ℝ) * (11 / 36) := by
  norm_num [coefficient, endpoint, moment, sum_range_succ]

/-- An exact rational upper bound for the central half of the full kernel. -/
theorem fullKernel_central_numeric :
    (∫ x in (0 : ℝ)..1, fullKernel x) ≤ (1 / 2 : ℝ) + (99162 / 1000000 : ℝ) * (11 / 36) := by
  have hcont : Continuous fullKernel :=
    (show LipschitzWith 100 fullKernel from
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [Real.dist_eq, NNReal.coe_ofNat] using fullKernel_lipschitz x y).continuous
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, ∑ k ∈ range 12, term x k :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hcont.intervalIntegrable _ _)
        ((continuous_finsetSum _ fun k _ ↦ continuous_term k).intervalIntegrable _ _)
        (fun _ hx ↦ fullKernel_le_polynomial hx)
    _ = ∑ k ∈ range 12, (-1) ^ (k + 1) * (coefficient π k * moment k) := by
      rw [intervalIntegral.integral_finsetSum
        (fun k _ ↦ (continuous_term k).intervalIntegrable _ _)]
      simp only [integral_term]
    _ ≤ ∑ k ∈ range 12, (-1) ^ (k + 1) * (coefficient (endpoint k) k * moment k) :=
      sum_le_sum fun k _ ↦ term_integral_le_endpoint k
    _ ≤ _ := numeric_certificate

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.fullKernel_central_numeric' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.fullKernel_central_numeric
