module

public import LegendreConjecture.WindowEnergy
import LegendreConjecture.IntervalUpperSieve
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds for tent rows and inverse-square mass from uniform bin mass. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real Finset intervalIntegral

private theorem weighted_sum_le_of_bins {ι : Type*} (S : Finset ι) (b u K : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1 / R, b i) ≤ C)
    (x : ℝ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hK : ∀ i ∈ S, K i ≤
      if ⌊R * |u i - x|⌋₊ = 0 then A else D / (⌊R * |u i - x|⌋₊ : ℝ) ^ 2) :
    (∑ i ∈ S, b i * K i) ≤ 2 * C * (A + 2 * D) := by
  let shell (i : ι) := ⌊R * |u i - x|⌋₊
  let cap (k : ℕ) := if k = 0 then A else D / (k : ℝ) ^ 2
  let n := S.sup shell + 1
  have hn : 0 < n := Nat.succ_pos _
  have hcap (k : ℕ) : 0 ≤ cap k := by
    dsimp [cap]
    split <;> positivity
  have hmass (k : ℕ) : (∑ i ∈ S with shell i = k, b i) ≤ 2 * C := by
    let T := S.filter fun i ↦ shell i = k
    have hrange (i : ι) (hi : i ∈ T) :
        (k : ℝ) / R ≤ |u i - x| ∧ |u i - x| < ((k : ℝ) + 1) / R := by
      have hshell := (mem_filter.mp hi).2
      have hlo := Nat.floor_le (mul_nonneg hR.le (abs_nonneg (u i - x)))
      have hhi := Nat.lt_floor_add_one (R * |u i - x|)
      change (shell i : ℝ) ≤ R * |u i - x| at hlo
      change R * |u i - x| < (shell i : ℝ) + 1 at hhi
      rw [hshell] at hlo hhi
      exact ⟨(div_le_iff₀ hR).2 (by simpa only [mul_comm] using hlo),
        (lt_div_iff₀ hR).2 (by simpa only [mul_comm] using hhi)⟩
    have hsub (U : Finset ι) (y : ℝ)
        (hy : U ⊆ S.filter (fun i ↦ y ≤ u i ∧ u i ≤ y + 1 / R)) :
        (∑ i ∈ U, b i) ≤ C :=
      (sum_le_sum_of_subset_of_nonneg hy (fun i hi _ ↦ hb i (mem_filter.mp hi).1)).trans (hbin y)
    have hright : (∑ i ∈ T with x ≤ u i, b i) ≤ C := by
      apply hsub _ (x + (k : ℝ) / R)
      intro i hi
      obtain ⟨hiT, hxi⟩ := mem_filter.mp hi
      obtain ⟨hlo, hhi⟩ := hrange i hiT
      rw [abs_of_nonneg (sub_nonneg.mpr hxi)] at hlo hhi
      rw [add_div] at hhi
      exact mem_filter.mpr ⟨(mem_filter.mp hiT).1, by linarith, by linarith⟩
    have hleft : (∑ i ∈ T with ¬ x ≤ u i, b i) ≤ C := by
      apply hsub _ (x - ((k : ℝ) + 1) / R)
      intro i hi
      obtain ⟨hiT, hxi⟩ := mem_filter.mp hi
      obtain ⟨hlo, hhi⟩ := hrange i hiT
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hxi))] at hlo hhi
      rw [add_div] at hhi ⊢
      exact mem_filter.mpr ⟨(mem_filter.mp hiT).1, by linarith, by linarith⟩
    change (∑ i ∈ T, b i) ≤ 2 * C
    rw [← sum_filter_add_sum_filter_not T (fun i ↦ x ≤ u i) b]
    linarith
  have hmap (i : ι) (hi : i ∈ S) : shell i ∈ Ico 0 n :=
    mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le (le_sup hi)⟩
  have hcaps : (∑ k ∈ Ico 0 n, cap k) ≤ A + 2 * D := by
    rw [sum_eq_sum_Ico_succ_bot hn]
    have htail : (∑ k ∈ Ico 1 n, cap k) = D * ∑ k ∈ Ico 1 n, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk0 : k ≠ 0 := Nat.ne_of_gt (mem_Ico.mp hk).1
      simp [cap, hk0, div_eq_mul_inv]
    rw [htail, show cap 0 = A by simp [cap], show Ico 1 n = Icc 1 (S.sup shell) from
      Ico_add_one_right_eq_Icc _ _, mul_comm 2 D]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_inv_sq_le_two _) hD)
  calc
    _ ≤ ∑ i ∈ S, b i * cap (shell i) :=
      sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hK i hi) (hb i hi)
    _ = ∑ k ∈ Ico 0 n, (∑ i ∈ S with shell i = k, b i) * cap k := by
      rw [← sum_fiberwise_of_maps_to hmap]
      apply sum_congr rfl
      intro k _
      rw [sum_mul]
      exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
    _ ≤ ∑ k ∈ Ico 0 n, (2 * C) * cap k :=
      sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hmass k) (hcap k)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hcaps (by positivity)

/-- Bin mass at scale `1 / R` bounds every tent-weighted cosine row. -/
theorem tent_rows_of_bins {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) {R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hbin : ∀ x : ℝ, (∑ j ∈ S with x ≤ u j ∧ u j ≤ x + 1 / R, b j) ≤ B / R)
    (a L : ℝ) (hL : R ≤ L) :
    ∀ i ∈ S, (∑ j ∈ S, b j *
      |∫ t in a + L / 2 - L..a + L / 2 + L, tentWeight (a + L / 2) L t *
        cos (t * (u i - u j))|) ≤ L * (40 * B / R) := by
  intro i _
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hL0 : 0 < L := hR0.trans_le hL
  let c := a + L / 2
  let K (j : ι) := |∫ t in c - L..c + L, tentWeight c L t * cos (t * (u i - u j))|
  have hK (j : ι) (_ : j ∈ S) :
      K j ≤ if ⌊R * |u j - u i|⌋₊ = 0 then 2 * L
        else (8 * L) / (⌊R * |u j - u i|⌋₊ : ℝ) ^ 2 := by
    let k := ⌊R * |u j - u i|⌋₊
    change K j ≤ if k = 0 then 2 * L else (8 * L) / (k : ℝ) ^ 2
    by_cases hk : k = 0
    · simpa only [hk, ite_true] using abs_integral_tentWeight_cos_le c L (u i - u j) hL0
    · rw [ite_eq_right hk]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hkR : (k : ℝ) ≤ R * |u j - u i| :=
        Nat.floor_le (mul_nonneg hR0.le (abs_nonneg _))
      have hkL : (k : ℝ) ≤ L * |u i - u j| := by
        rw [abs_sub_comm]
        exact hkR.trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
      have hv : u i - u j ≠ 0 := by
        intro heq
        rw [heq, abs_zero, mul_zero] at hkL
        exact hk0.not_ge hkL
      calc
        K j ≤ 8 / (L * (u i - u j) ^ 2) :=
          abs_integral_tentWeight_cos_le_decay c L hL0 hv
        _ = (8 * L) / (L * |u i - u j|) ^ 2 := by
          rw [mul_pow, sq_abs]
          field_simp
        _ ≤ (8 * L) / (k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hk0.le hkL 2)
  change (∑ j ∈ S, b j * K j) ≤ _
  calc
    _ ≤ 2 * (B / R) * (2 * L + 2 * (8 * L)) :=
      weighted_sum_le_of_bins S b u K hb hR0 (by positivity) hbin (u i)
        (by positivity) (by positivity) hK
    _ ≤ 2 * (B / R) * (20 * L) :=
      mul_le_mul_of_nonneg_left (by linarith only [hL0]) (by positivity)
    _ = L * (40 * B / R) := by ring

/-- Unit-bin mass controls the inverse-square sum outside the central interval. -/
theorem exterior_mass_of_bins {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) {B : ℝ} (hB : 0 ≤ B)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1, b i) ≤ B)
    (hu : ∀ i ∈ S, 1 < |u i|) :
    (∑ i ∈ S, b i / u i ^ 2) ≤ 4 * B := by
  have hbin' (x : ℝ) : (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1 / (1 : ℝ), b i) ≤ B := by
    simpa only [div_one] using hbin x
  have hK (i : ι) (hi : i ∈ S) :
      1 / u i ^ 2 ≤ if ⌊1 * |u i - 0|⌋₊ = 0 then 0 else 1 / (⌊1 * |u i - 0|⌋₊ : ℝ) ^ 2 := by
    simp only [sub_zero, one_mul]
    have hk : 1 ≤ ⌊|u i|⌋₊ := Nat.le_floor (by simpa using (hu i hi).le)
    have hk0 : (0 : ℝ) < (⌊|u i|⌋₊ : ℝ) := by exact_mod_cast hk
    rw [ite_eq_right (Nat.ne_of_gt hk), ← sq_abs]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ hk0.le (Nat.floor_le (abs_nonneg _)) 2)
  calc
    _ ≤ 2 * B * (0 + 2 * 1) := by
      simpa only [← mul_div_assoc, mul_one] using
        weighted_sum_le_of_bins S b u (fun i ↦ 1 / u i ^ 2) hb zero_lt_one hB hbin' 0
          le_rfl zero_le_one hK
    _ = 4 * B := by ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.tent_rows_of_bins' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.tent_rows_of_bins

/-- info: 'LegendreConjecture.OneSidedZeros.exterior_mass_of_bins' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exterior_mass_of_bins
