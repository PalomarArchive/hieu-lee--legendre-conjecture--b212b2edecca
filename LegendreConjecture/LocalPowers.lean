module

public import LegendreConjecture.UniformWindows
import all LegendreConjecture.PrimePowers
import all LegendreConjecture.KernelMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A power count over the whole local window, without abc. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real Finset PrimePowerFilter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log vonMangoldt_eq_zero_iff)

private theorem cell_count {k n : ℕ} (hn : 100 ≤ (n : ℝ)) (hk : k ≤ 2 * n) :
    ((insert (k^2) (properPrimePowers k)).card : ℝ) ≤ 10 * log n := by
  let S := properPrimePowers k
  have hw (m : S) := prime_exponent_witness (n := k) (m := m.val)
    (mem_Ioo.mp (mem_filter.mp m.property).1)
    (mem_filter.mp m.property).2.2 (mem_filter.mp m.property).2.1
  let r (m : S) := (hw m).choose
  have hspec (m : S) : 2 ≤ r m ∧ (∃ a : ℕ, a ^ r m = m.val) ∧
      (r m : ℝ) ≤ 8 * log n := by
    obtain ⟨hr,⟨a,ha⟩,_⟩ := (hw m).choose_spec
    have hr' := (Nat.mem_primesLE.mp (mem_erase.mp hr).2).2.two_le
    refine ⟨hr', ⟨a,ha⟩, ?_⟩
    have hk' : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk
    have hm : (2 : ℝ) ^ (r m) ≤ (n : ℝ) ^ 4 := by
      have hu : 2 ^ (r m) ≤ k^2 + 2 * k :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mem_primesLE.mp (mem_erase.mp hr).2).1).trans
          (Nat.pow_log_le_self 2 (by
            have := (mem_Ioo.mp (mem_filter.mp m.property).1).1
            have := (mem_Ioo.mp (mem_filter.mp m.property).1).2
            nlinarith))
      have hv : (2 : ℝ) ^ r m ≤ (k : ℝ)^2 + 2 * k := by exact_mod_cast hu
      exact hv.trans (by nlinarith [sq_nonneg ((n : ℝ)^2 - 5), Nat.cast_nonneg (α := ℝ) k])
    have he := log_le_log (by positivity) hm
    rw [log_pow, log_pow, Nat.cast_ofNat] at he
    linarith only [he, mul_le_mul_of_nonneg_left (show (1 : ℝ)/2 ≤ log 2 by
      linarith [log_two_gt_d9]) (Nat.cast_nonneg (r m))]
  have hinj : Function.Injective r := by
    intro a b he
    obtain ⟨x,hx⟩ := (hspec a).2.1
    obtain ⟨y,hy⟩ := (hspec b).2.1
    rw [he] at hx
    have hxy := eq_of_pow_mem_square_interval (n := k) (hspec b).1
      (hx ▸ mem_Ioo.mp (mem_filter.mp a.property).1 : x ^ r b ∈ Set.Ioo _ _)
      (hy ▸ mem_Ioo.mp (mem_filter.mp b.property).1 : y ^ r b ∈ Set.Ioo _ _)
    exact Subtype.ext (hx.symm.trans (hxy ▸ hy))
  have hc : S.card ≤ ⌊8 * log n⌋₊ := by
    have h := card_le_card_of_injOn r (s := S.attach) (t := Icc 1 ⌊8 * log n⌋₊)
      (fun m _ ↦ mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hspec m).1,
        Nat.le_floor (hspec m).2.2⟩) hinj.injOn
    simpa using h
  have hl : 1 ≤ log n := (le_log_iff_exp_le (by linarith : 0 < (n : ℝ))).mpr
    (by linarith [exp_one_lt_three])
  have hu := (card_insert_le (k^2) S).trans (Nat.add_le_add_right hc 1)
  have he : ((insert (k^2) S).card : ℝ) ≤ (⌊8 * log n⌋₊ : ℝ) + 1 := by exact_mod_cast hu
  exact he.trans (by linarith [Nat.floor_le (show 0 ≤ 8 * log n by linarith)])

/-- The raw weight of the non-prime terms within `H * n` of the square center is
`O(H log² n / n)`. -/
theorem local_nonprime_weight {η : ℝ → ℝ} (hη : BumpBounds η) {n : ℕ} {H : ℝ}
    (hH : 2 ≤ H) (hn : 100 * H ≤ (n : ℝ)) (S : Finset ℕ)
    (hS : ∀ m ∈ S, ¬ m.Prime ∧ |(m : ℝ) - squareCenter n| ≤ H * n) :
    ∑ m ∈ S, primeWeight η n m ≤ 1000 * H * (log n)^2 / n := by
  classical
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  have hH0 : 0 ≤ H := by linarith
  let J := S.filter IsPrimePow
  let K := Icc (n - ⌈H⌉₊ - 1) (n + ⌈H⌉₊ + 2)
  let P (k : ℕ) := insert (k^2) (properPrimePowers k)
  have hceil := Nat.le_ceil H
  have hceil' := Nat.ceil_lt_add_one hH0
  have hkc : ⌈H⌉₊ + 2 ≤ n := by
    exact_mod_cast (show (⌈H⌉₊ : ℝ) + 2 ≤ n by linarith)
  have hKcard : (K.card : ℝ) ≤ 6 * H := by
    have h : K.card ≤ 2 * ⌈H⌉₊ + 4 := by unfold K; rw [Nat.card_Icc]; omega
    have h' : (K.card : ℝ) ≤ 2 * (⌈H⌉₊ : ℝ) + 4 := by exact_mod_cast h
    linarith
  have hsub : J ⊆ K.biUnion P := by
    intro m hm
    obtain ⟨hs, hpow⟩ := mem_filter.mp hm
    obtain ⟨hnp, hd⟩ := hS m hs
    rw [squareCenter, abs_le] at hd
    have hsq : (m : ℝ) < ((m.sqrt : ℝ) + 1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' m
    have hlo : (m.sqrt : ℝ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
    have hk1 : (n : ℝ) ≤ m.sqrt + (⌈H⌉₊ : ℝ) + 1 := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_right hceil hn0.le,
        mul_pos (sub_pos.mpr h) (show 0 < (m.sqrt : ℝ) + 1 by positivity)]
    have hk2 : (m.sqrt : ℝ) ≤ n + (⌈H⌉₊ : ℝ) + 2 := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_right hceil hn0.le,
        mul_pos (sub_pos.mpr h) hn0, mul_pos (sub_pos.mpr h)
          (show 0 < (m.sqrt : ℝ) by linarith)]
    have hk1' : n ≤ m.sqrt + ⌈H⌉₊ + 1 := by exact_mod_cast hk1
    have hk2' : m.sqrt ≤ n + ⌈H⌉₊ + 2 := by exact_mod_cast hk2
    refine mem_biUnion.mpr ⟨m.sqrt, mem_Icc.mpr ⟨by omega, hk2'⟩, mem_insert.mpr ?_⟩
    rcases (Nat.sqrt_le' m).eq_or_lt with he | he
    · exact Or.inl he.symm
    · exact Or.inr (mem_filter.mpr ⟨mem_Ioo.mpr ⟨he, Nat.lt_succ_sqrt' m⟩, hnp, hpow⟩)
  have hj : (J.card : ℝ) ≤ 60 * H * log n := by
    calc
      _ ≤ ∑ k ∈ K, ((P k).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _ ∈ K, 10 * log n := sum_le_sum fun k hk ↦
        cell_count (n := n) (by linarith) (by have := (mem_Icc.mp hk).2; omega)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right hKcard hl]
  have hw (m : ℕ) (hm : m ∈ J) : primeWeight η n m ≤ 6 * log n / n := by
    have hd := (hS m (mem_filter.mp hm).1).2
    rw [squareCenter, abs_le] at hd
    have hs : (n : ℝ)^2 ≤ 4 * m := by nlinarith
    have hp : 0 < (m : ℝ) := by nlinarith
    have hr : (n : ℝ) ≤ 2 * sqrt m :=
      (sq_le_sq₀ hn0.le (by positivity)).mp (by nlinarith [sq_sqrt hp.le])
    have hu : (m : ℝ) ≤ (n : ℝ)^3 := by
      nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (n : ℝ)),
        mul_le_mul_of_nonneg_right hH (sq_nonneg (n : ℝ))]
    have hv : vonMangoldt m ≤ 3 * log n := vonMangoldt_le_log.trans
      (by simpa only [log_pow, Nat.cast_ofNat] using log_le_log hp hu)
    unfold primeWeight
    rw [div_le_div_iff₀ (sqrt_pos.2 hp) hn0]
    have ha := mul_le_of_le_one_right (vonMangoldt_nonneg (n := m))
      (hη.le_one (log m - log (squareCenter n)))
    linarith only [mul_le_mul_of_nonneg_right (ha.trans hv) hn0.le,
      mul_le_mul_of_nonneg_left hr hl]
  rw [← sum_subset (show J ⊆ S from filter_subset _ _) (fun m hm h ↦ by
    have hp : ¬ IsPrimePow m := fun hp ↦ h (mem_filter.mpr ⟨hm, hp⟩)
    simp [primeWeight, vonMangoldt_eq_zero_iff.mpr hp])]
  calc
    _ ≤ ∑ _ ∈ J, 6 * log n / n := sum_le_sum hw
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn0.le
      nlinarith only [mul_le_mul_of_nonneg_right hj hl, mul_nonneg hH0 (sq_nonneg (log (n : ℝ)))]

theorem local_nonprime_mass {η : ℝ → ℝ} (hη : BumpBounds η) {n : ℕ} {H : ℝ}
    (hH : 2 ≤ H) (hn : 100 * H ≤ (n : ℝ)) (S : Finset ℕ)
    (hS : ∀ m ∈ S, ¬ m.Prime ∧ |(m : ℝ) - squareCenter n| ≤ H * n) :
    |∑ m ∈ S, primeWeight η n m * fullKernel (logOffset n m)| ≤
      1000 * H * (log n)^2 / n := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m _ ↦ ?_).trans
    (local_nonprime_weight hη hH hn S hS))
  rw [abs_mul, abs_of_nonneg (hη.weight_nonneg n m)]
  exact mul_le_of_le_one_right (hη.weight_nonneg n m) (abs_fullKernel_le_one _)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.local_nonprime_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.local_nonprime_mass
