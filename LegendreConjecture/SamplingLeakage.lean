module

public import LegendreConjecture.SievedSampling
public import LegendreConjecture.SampledPrimeCount

import LegendreConjecture.IntervalUpperSieve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The total off-center contribution of the integer sampling kernel. -/

public section

namespace LegendreConjecture.IntegerSampling

open ArithmeticFunction Finset

private theorem sum_inv_dist_sq_le_four (S : Finset ℕ) (m : ℕ) (hm : m ∉ S) :
    (∑ k ∈ S, (1 : ℝ) / (Nat.dist k m : ℝ) ^ 2) ≤ 4 := by
  have hhalf (T : Finset ℕ) (hTS : T ⊆ S)
      (hinj : Set.InjOn (fun k ↦ Nat.dist k m) T) :
      (∑ k ∈ T, (1 : ℝ) / (Nat.dist k m : ℝ) ^ 2) ≤ 2 := by
    refine (sum_le_sum_of_injOn (fun k ↦ Nat.dist k m) hinj
      (t := Icc 1 (S.sup id + m)) ?_ (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ by positivity)).trans (sum_inv_sq_le_two _)
    rintro d hd
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
    have hkS := hTS hk
    have hne : k ≠ m := fun h ↦ hm (h ▸ hkS)
    refine mem_Icc.mpr ⟨Nat.dist_pos_of_ne hne, ?_⟩
    have hsup : k ≤ S.sup id := le_sup (f := id) hkS
    unfold Nat.dist
    omega
  have habove := hhalf (S.filter (fun k ↦ m < k)) (filter_subset _ _) (by
    intro i hi j hj hij
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    change Nat.dist i m = Nat.dist j m at hij
    rw [Nat.dist_eq_sub_of_le_right hi'.le, Nat.dist_eq_sub_of_le_right hj'.le] at hij
    omega)
  have hbelow := hhalf (S.filter (fun k ↦ ¬ m < k)) (filter_subset _ _) (by
    intro i hi j hj hij
    have hi' := not_lt.mp (mem_filter.mp hi).2
    have hj' := not_lt.mp (mem_filter.mp hj).2
    change Nat.dist i m = Nat.dist j m at hij
    rw [Nat.dist_eq_sub_of_le hi', Nat.dist_eq_sub_of_le hj'] at hij
    omega)
  rw [← S.sum_filter_add_sum_filter_not (fun k ↦ m < k)]
  linarith only [habove, hbelow]

private theorem sampling_leakage_term {m k : ℕ} (hm : 3 ≤ m) (hk : 0 < k)
    (hne : k ≠ m) (hz : |Real.log ((k : ℝ) / m)| ≤ 1) {a : ℝ} (ha : 0 < a) :
    |Real.sqrt m / Real.sqrt k * vonMangoldt k *
      (Real.sinc (Real.pi * sieveOffset m k) * Real.sinc (a * sieveOffset m k) ^ 4)| ≤
      32 * Real.log m / (m * a ^ 4) * (1 / (Nat.dist k m : ℝ) ^ 2) := by
  have hm₀ : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm₀
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm₃ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hk_bound : (k : ℝ) ≤ 3 * m :=
    (div_le_iff₀ hm').mp (((Real.log_le_iff_le_exp (div_pos hk' hm')).mp
      (abs_le.mp hz).2).trans Real.exp_one_lt_three.le)
  have hm_bound : (m : ℝ) / k ≤ 3 := by
    have hlog : Real.log ((m : ℝ) / k) ≤ 1 := by
      have h := (abs_le.mp hz).1
      rw [Real.log_div hk'.ne' hm'.ne'] at h
      rw [Real.log_div hm'.ne' hk'.ne']
      linarith only [h]
    exact ((Real.log_le_iff_le_exp (div_pos hm' hk')).mp hlog).trans Real.exp_one_lt_three.le
  have hsqrt : Real.sqrt m / Real.sqrt k ≤ 2 := by
    rw [← Real.sqrt_div hm'.le, Real.sqrt_le_iff]
    exact ⟨by norm_num, hm_bound.trans (by norm_num)⟩
  have hΛ : vonMangoldt k ≤ 2 * Real.log m := by
    rw [← show Real.log ((m : ℝ) ^ 2) = 2 * Real.log m by simp [Real.log_pow]]
    apply vonMangoldt_le_log.trans (Real.log_le_log hk' (hk_bound.trans ?_))
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hm₃ hm'.le
  let d : ℝ := Nat.dist k m
  have hd : 1 ≤ d := by
    change (1 : ℝ) ≤ (Nat.dist k m : ℝ)
    exact_mod_cast (Nat.dist_pos_of_ne hne : 1 ≤ Nat.dist k m)
  have hdabs : d = |(k : ℝ) - m| := by
    dsimp [d]
    rcases le_total k m with hkm | hmk
    · rw [Nat.dist_eq_sub_of_le hkm, Nat.cast_sub hkm,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hkm)), neg_sub]
    · rw [Nat.dist_eq_sub_of_le_right hmk, Nat.cast_sub hmk,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmk))]
  have hd_offset : d / 2 ≤ |sieveOffset m k| := by
    rw [hdabs]
    exact abs_sub_div_two_le_abs_mul_log hm₀ hk hz
  have hpower : d ^ 2 ≤ 8 * |sieveOffset m k| ^ 3 := calc
    d ^ 2 ≤ d ^ 3 := by
      simpa only [pow_succ d 2, mul_one] using mul_le_mul_of_nonneg_left hd (sq_nonneg d)
    _ ≤ (2 * |sieveOffset m k|) ^ 3 :=
      pow_le_pow_left₀ (zero_le_one.trans hd) ((div_le_iff₀ (by norm_num)).mp hd_offset |>.trans_eq
        (mul_comm _ _)) 3
    _ = 8 * |sieveOffset m k| ^ 3 := by ring
  have hkernel : |Real.sinc (Real.pi * sieveOffset m k) * Real.sinc (a * sieveOffset m k) ^ 4| ≤
      (8 / ((m : ℝ) * a ^ 4)) * (1 / d ^ 2) := calc
    _ ≤ 1 / ((m : ℝ) * a ^ 4 * |sieveOffset m k| ^ 3) :=
      abs_sinc_pi_mul_log_mul_sinc_pow_four_le hm₀ hk hne hz ha
    _ ≤ 1 / ((m : ℝ) * a ^ 4 * (d ^ 2 / 8)) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (by norm_num)).mpr (hpower.trans_eq (mul_comm _ _))) (by positivity)
    _ = _ := by field_simp
  have hcoeff : 0 ≤ Real.sqrt m / Real.sqrt k * vonMangoldt k :=
    mul_nonneg (by positivity) vonMangoldt_nonneg
  rw [abs_mul, abs_of_nonneg hcoeff]
  calc
    _ ≤ (2 * (2 * Real.log m)) * ((8 / ((m : ℝ) * a ^ 4)) * (1 / d ^ 2)) :=
      mul_le_mul (mul_le_mul hsqrt hΛ vonMangoldt_nonneg (by norm_num)) hkernel
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Away from the center, the sinc kernel contributes at most this finite leakage bound. -/
theorem sampling_leakage {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha : 0 < a) (S : Finset ℕ)
    (hS : ∀ k ∈ S, 0 < k ∧ k ≠ m ∧ |Real.log ((k : ℝ) / m)| ≤ 1) :
    (∑ k ∈ S, |Real.sqrt m / Real.sqrt k * vonMangoldt k *
      (Real.sinc (Real.pi * sieveOffset m k) * Real.sinc (a * sieveOffset m k) ^ 4)|) ≤
      128 * Real.log m / (m * a ^ 4) := by
  have hnot : m ∉ S := fun h ↦ (hS m h).2.1 rfl
  calc
    _ ≤ ∑ k ∈ S, 32 * Real.log m / (m * a ^ 4) * (1 / (Nat.dist k m : ℝ) ^ 2) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk₀, hne, hz⟩ := hS k hk
      exact sampling_leakage_term hm hk₀ hne hz ha
    _ ≤ (32 * Real.log m / (m * a ^ 4)) * 4 := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left (sum_inv_dist_sq_le_four S m hnot)
      have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hm₁)) (by positivity)
    _ = _ := by ring

/-- The arithmetic sample with any bounded taper.
The analytic reconstruction of the sample from zeros is a separate step. -/
@[expose] noncomputable def arithmeticSample (S : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) (a : ℝ) :=
  ∑ k ∈ S, w k * (Real.sqrt m / Real.sqrt k * vonMangoldt k *
    (Real.sinc (Real.pi * sieveOffset m k) * Real.sinc (a * sieveOffset m k) ^ 4))

theorem arithmeticSample_error {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha : 0 < a)
    {S : Finset ℕ} (hc : m ∈ S) (hS : ∀ k ∈ S, 0 < k ∧ |Real.log ((k : ℝ) / m)| ≤ 1)
    {w : ℕ → ℝ} (hw : w m = 1) (hb : ∀ k ∈ S, |w k| ≤ 1) :
    |arithmeticSample S w m a - vonMangoldt m| ≤ 128 * Real.log m / (m * a ^ 4) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs := (Real.sqrt_pos.mpr hm').ne'
  rw [arithmeticSample, ← add_sum_erase _ _ hc]
  simp only [hw, div_self hs, sieveOffset, div_self hm'.ne', Real.log_one, mul_zero,
    Real.sinc_zero, one_pow, one_mul, mul_one, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (sampling_leakage hm ha (S.erase m) ?_))
  · intro k hk
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb k (mem_of_mem_erase hk))
  · intro k hk
    obtain ⟨hne,hmem⟩ := mem_erase.mp hk
    exact ⟨(hS k hmem).1,hne,(hS k hmem).2⟩

theorem arithmeticSample_gt_iff_prime {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha : 0 < a)
    (hscale : 512 < m * a ^ 4) {S : Finset ℕ} (hc : m ∈ S)
    (hS : ∀ k ∈ S, 0 < k ∧ |Real.log ((k : ℝ) / m)| ≤ 1)
    {w : ℕ → ℝ} (hw : w m = 1) (hb : ∀ k ∈ S, |w k| ≤ 1) :
    3 * Real.log m / 4 < arithmeticSample S w m a ↔ m.Prime := by
  apply sample_gt_threshold_iff_prime (by omega)
  apply (arithmeticSample_error hm ha hc hS hw hb).trans_lt
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < m * a ^ 4)]
  linarith only [mul_lt_mul_of_pos_left hscale hl]

end LegendreConjecture.IntegerSampling

/-- info: 'LegendreConjecture.IntegerSampling.sampling_leakage' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.sampling_leakage

/-- info: 'LegendreConjecture.IntegerSampling.arithmeticSample_gt_iff_prime' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.arithmeticSample_gt_iff_prime
