module

public import LegendreConjecture.RadicalFiber
import all LegendreConjecture.IntervalUpperSieve
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Grouping the full harmonic sum by radicals gives finite dual sieve weights.
The rounding error still costs at most 4R², as in the squarefree sieve. -/

public section

namespace LegendreConjecture

open Finset
open scoped ArithmeticFunction.Moebius

@[expose] noncomputable def sieveHarmonic (R : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 R, 1 / (m : ℝ)

private def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

private theorem rad_mem {m R : ℕ} (hm : m ∈ Icc 1 R) : rad m ∈ Icc 1 R :=
  mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) (mem_Icc.mp hm).1,
    (Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.prod_primeFactors_dvd m)).trans (mem_Icc.mp hm).2⟩

private noncomputable def fiberMass (R k : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 R with rad m = k, 1 / (m : ℝ)

private noncomputable def dual (R k : ℕ) : ℝ := (μ k : ℝ) * fiberMass R k

private theorem fiber_nonneg (R k : ℕ) : 0 ≤ fiberMass R k :=
  sum_nonneg fun _ _ ↦ by positivity

private theorem total_fiber (R : ℕ) : ∑ k ∈ Icc 1 R, fiberMass R k = sieveHarmonic R :=
  sum_fiberwise_of_maps_to (fun _ h ↦ rad_mem h) _

private theorem weight_eq (R k : ℕ) : (μ k : ℝ) * dual R k = fiberMass R k := by
  by_cases hs : Squarefree k
  · have hm := congrArg (fun z : ℤ ↦ (z : ℝ)) (ArithmeticFunction.moebius_sq (n := k))
    simp only [hs,ite_true,Int.cast_pow,Int.cast_one] at hm
    rw [dual,← mul_assoc,← sq,hm,one_mul]
  have h : fiberMass R k = 0 := by
    apply sum_eq_zero
    intro m hm
    exact (hs ((mem_filter.mp hm).2 ▸ (show Squarefree (rad m) by
      rw [rad, ← Nat.radical_eq_prod_primeFactors]
      exact UniqueFactorizationMonoid.squarefree_radical))).elim
  simp [dual,h]

private theorem diagonal_bound (R : ℕ) :
    (∑ k ∈ Icc 1 R, (k.totient : ℝ) * dual R k ^ 2) ≤ sieveHarmonic R := by
  rw [← total_fiber]
  apply sum_le_sum
  intro k hk
  let S := (Icc 1 R).filter fun m ↦ rad m = k
  have hrad (m : ℕ) (hm : m ∈ S) : rad m = k := (mem_filter.mp hm).2
  have h : (k.totient : ℝ) * fiberMass R k ≤ 1 := by
    apply totient_fiber_le_one S (mem_Icc.mp hk).1
    · intro m hm
      exact ⟨(mem_Icc.mp (mem_filter.mp hm).1).1, by
        rw [← hrad m hm,rad,Nat.primeFactors_prod_primeFactors]⟩
    · intro m hm
      rw [← hrad m hm]
      exact Nat.prod_primeFactors_dvd m
  rw [show dual R k ^ 2 = fiberMass R k * fiberMass R k by
    calc
      _ = (μ k : ℝ) * dual R k * fiberMass R k := by unfold dual; ring
      _ = _ := by rw [weight_eq], ← mul_assoc]
  exact mul_le_of_le_one_left (fiber_nonneg _ _) h

private theorem rounding_bound (R : ℕ) :
    (∑ d ∈ Icc 1 R, |upperSieveWeights R (dual R) d|) ≤ 2 * R := by
  apply le_trans _ (sum_divisor_ratios_le R)
  apply sum_le_sum
  intro d _
  rw [upperSieveWeights,abs_mul,Nat.abs_cast]
  grw [abs_sum_le_sum_abs]
  let U := (Icc 1 R).filter (fun m ↦ d ∣ rad m)
  have he : (∑ k ∈ Icc 1 R with d ∣ k, fiberMass R k) = ∑ m ∈ U, 1 / (m : ℝ) := by
    have hmap : ∀ m ∈ U, rad m ∈ (Icc 1 R).filter (d ∣ ·) := fun m hm ↦
      mem_filter.mpr ⟨rad_mem (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
    rw [← sum_fiberwise_of_maps_to hmap]
    apply sum_congr rfl
    intro k hk
    unfold fiberMass
    have heq : (Icc 1 R).filter (fun m ↦ rad m = k) = U.filter (fun m ↦ rad m = k) := by
      ext m
      simp only [U,mem_filter]
      exact ⟨fun h ↦ ⟨⟨h.1,h.2.symm ▸ (mem_filter.mp hk).2⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩
    rw [heq]
  calc
    _ ≤ (d : ℝ) * ∑ k ∈ Icc 1 R with d ∣ k, fiberMass R k := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      apply sum_le_sum
      intro k _
      rw [dual,abs_mul,abs_mul,abs_of_nonneg (fiber_nonneg R k)]
      have ha (m : ℕ) : |(μ m : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (fiber_nonneg R k))
        (ha _)).trans
        (mul_le_of_le_one_left (fiber_nonneg R k) (ha _))
    _ = ∑ m ∈ U, (d : ℝ) / m := by rw [he,mul_sum]; simp only [← mul_div_assoc,mul_one]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
      intro m hm
      exact mem_filter.mpr ⟨(mem_filter.mp hm).1,
        dvd_trans (mem_filter.mp hm).2 (Nat.prod_primeFactors_dvd m)⟩

theorem card_primes_Ioc_mul_harmonic_sq_le {A H R : ℕ} (hR : 1 ≤ R) (hA : R ≤ A) :
    (#{p ∈ Ioc A (A + H) | p.Prime} : ℝ) * sieveHarmonic R ^ 2 ≤
      H * sieveHarmonic R + (2 * (R : ℝ)) ^ 2 := by
  have ht := upperSieve_bound hR (filter_subset Nat.Prime (Ioc A (A + H))) (by
    intro p hp
    obtain ⟨hmem,hprime⟩ := mem_filter.mp hp
    rw [Nat.Prime.minFac_eq hprime]
    exact hA.trans_lt (mem_Ioc.mp hmem).1) (dual R)
  simp_rw [weight_eq,total_fiber] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left (diagonal_bound _) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ abs_nonneg _)) (rounding_bound _) 2))

theorem log_le_twice_sieveHarmonic (n : ℕ) :
    Real.log n ≤ 2 * sieveHarmonic n.sqrt := by
  have hl : Real.log ((n.sqrt + 1 : ℕ) : ℝ) ≤ sieveHarmonic n.sqrt := by
    simpa only [sieveHarmonic, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div] using log_add_one_le_harmonic n.sqrt
  by_cases hn : n = 0
  · simp [hn,sieveHarmonic]
  have hu : (n : ℝ) ≤ ((n.sqrt + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have h := Real.log_le_log (by positivity) hu
  rw [Real.log_pow, Nat.cast_ofNat] at h
  linarith only [h,hl]

end LegendreConjecture

/-- info: 'LegendreConjecture.card_primes_Ioc_mul_harmonic_sq_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.card_primes_Ioc_mul_harmonic_sq_le
