module

public import LegendreConjecture.OneSidedZeros
import all LegendreConjecture.PronicSignal
import LegendreConjecture.IntervalUpperSieve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr

/-! Short-interval upper sieving on the logarithmic frequency scale. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real Filter Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

private theorem support_bounds {η : ℝ → ℝ} (hsupp : ∀ x, 1 ≤ |x| → η x = 0)
    {n m : ℕ} (hn : 100 ≤ (n : ℝ)) (hm : 1 ≤ m) (hne : primeWeight η n m ≠ 0) :
    (n : ℝ) ^ 2 ≤ 4 * m ∧ (m : ℝ) ≤ 8 * (n : ℝ) ^ 2 := by
  have hx : 0 < squareCenter n := by unfold squareCenter; positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hm
  have hlog : |log m - log (squareCenter n)| < 1 := by
    by_contra! h
    exact hne (by simp [primeWeight, hsupp _ h])
  obtain ⟨hl, hu⟩ := abs_lt.mp hlog
  have left := exp_le_exp.mpr (show log (squareCenter n) ≤ log m + 1 by linarith)
  have right := exp_le_exp.mpr (show log m ≤ log (squareCenter n) + 1 by linarith)
  rw [exp_add, exp_log hx, exp_log hm'] at left right
  have hl' := left.trans (mul_le_mul_of_nonneg_left exp_one_lt_three.le hm'.le)
  have hu' := right.trans (mul_le_mul_of_nonneg_left exp_one_lt_three.le hx.le)
  unfold squareCenter at hl' hu'
  constructor <;> nlinarith

private theorem frequency_span {n a m : ℕ} {R x : ℝ} (hn : 100 ≤ (n : ℝ))
    (ha : 1 ≤ a) (ham : a ≤ m) (hm : (m : ℝ) ≤ 8 * (n : ℝ) ^ 2)
    (hl : x ≤ logOffset n a) (hu : logOffset n m ≤ x + 1 / R) :
    (m : ℝ) - a ≤ 8 * n / R := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast Nat.lt_of_succ_le ha
  have ham' : (a : ℝ) ≤ m := by exact_mod_cast ham
  have h := abs_sub_div_le_abs_log_sub (ha'.trans_le ham') ha' hm (ham'.trans hm)
  rw [abs_of_nonneg (sub_nonneg.mpr ham'),
    abs_of_nonneg (sub_nonneg.mpr (log_le_log ha' ham'))] at h
  have hn' : 0 < (n : ℝ) := by linarith
  have hh : (n : ℝ) * (log m - log a) ≤ 1 / R := by
    unfold logOffset height at hl hu
    linarith only [hl, hu, log_le_log ha' ham']
  calc
    _ ≤ (log m - log a) * (8 * (n : ℝ)^2) := (div_le_iff₀ (by positivity)).mp h
    _ = 8 * n * ((n : ℝ) * (log m - log a)) := by ring
    _ ≤ 8 * n * (1 / R) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

private theorem bin_geometry {n a : ℕ} {R : ℝ} (hn : 100 ≤ (n : ℝ))
    (hR : 1 ≤ R) (hr : R ^ 2 ≤ (n : ℝ))
    (ha : (n : ℝ) ^ 2 ≤ 4 * a) (ha' : (a : ℝ) ≤ 8 * (n : ℝ) ^ 2) :
    let H := ⌈9 * (n : ℝ) / R⌉₊
    (n : ℝ) ≤ (H : ℝ) ^ 2 ∧ (H : ℝ) ≤ 10 * n / R ∧ H ≤ a - 1 ∧ a - 1 + H ≤ H ^ 6 := by
  intro H
  have hR' : 0 < R := by linarith
  have hrn : R ≤ n := by nlinarith
  have hl : 9 * (n : ℝ) ≤ H * R := (div_le_iff₀ hR').mp (Nat.le_ceil _)
  have huh : (H : ℝ) ≤ 10 * n / R := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 9 * (n : ℝ) / R by positivity)).le.trans
    field_simp
    linarith
  have hH : R ≤ H := by nlinarith
  have hsq : (n : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
  have hu : (H : ℝ) ≤ 10 * n := huh.trans (div_le_self (by positivity) hR)
  refine ⟨hsq, huh, ?_, ?_⟩
  · have : H + 1 ≤ a := by exact_mod_cast (show (H : ℝ) + 1 ≤ a by nlinarith)
    omega
  · apply (Nat.add_le_add_right (Nat.sub_le a 1) H).trans
    suffices (a : ℝ) + H ≤ (H : ℝ) ^ 6 by exact_mod_cast this
    calc
      _ ≤ 10 * (n : ℝ) ^ 2 := by nlinarith
      _ ≤ (n : ℝ) ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (n : ℝ))]
      _ ≤ ((H : ℝ) ^ 2) ^ 3 := by gcongr
      _ = _ := by ring

/-- The mass bound holds simultaneously for all centers, scales through √n, and
subsets of the positive integers, for every bump bounded by one on its support. -/
theorem eventually_frequency_mass :
    ∀ᶠ n : ℕ in atTop, ∀ (η : ℝ → ℝ), (∀ x, η x ≤ 1) → (∀ x, 1 ≤ |x| → η x = 0) →
      ∀ (S : Finset ℕ), (∀ m ∈ S, 1 ≤ m) → ∀ R : ℝ, 1 ≤ R → R ^ 2 ≤ n → ∀ x : ℝ,
        (∑ m ∈ S with x ≤ logOffset n m ∧ logOffset n m ≤ x + 1 / R,
          primeWeight η n m) ≤ 2000 / R := by
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 eventually_mangoldt_Ioc_le
  filter_upwards [eventually_ge_atTop (100 : ℕ), eventually_ge_atTop (H₀ ^ 2)] with n hn hn'
  intro η hη hsupp S hS R hR hr x
  have hnR : 100 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR' : 0 < R := by linarith
  have hn'R : 0 < (n : ℝ) := by linarith
  let I := S.filter (fun m ↦ x ≤ logOffset n m ∧ logOffset n m ≤ x + 1 / R)
  let J := I.filter (fun m ↦ primeWeight η n m ≠ 0)
  have heq : (∑ m ∈ I, primeWeight η n m) = ∑ m ∈ J, primeWeight η n m := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm h
    exact not_ne_iff.mp fun hne ↦ h (mem_filter.mpr ⟨hm, hne⟩)
  rw [heq]
  by_cases hj : J.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hj, sum_empty]
    positivity
  let a := J.min' hj
  have ha : a ∈ J := min'_mem _ _
  have mem (m : ℕ) (hm : m ∈ J) :
      1 ≤ m ∧ (x ≤ logOffset n m ∧ logOffset n m ≤ x + 1 / R) ∧
        (n : ℝ)^2 ≤ 4 * m ∧ (m : ℝ) ≤ 8 * (n : ℝ)^2 := by
    obtain ⟨hi, hne⟩ := mem_filter.mp hm
    obtain ⟨hs, hx⟩ := mem_filter.mp hi
    exact ⟨hS m hs, hx, support_bounds hsupp hnR (hS m hs) hne⟩
  obtain ⟨ha1, hax, hal, hau⟩ := mem a ha
  let H := ⌈9 * (n : ℝ) / R⌉₊
  obtain ⟨hHsq, hH, hHa, hH6⟩ := bin_geometry hnR hR hr hal hau
  have hH₀' : H₀ ≤ H := by
    change (n : ℝ) ≤ (H : ℝ)^2 at hHsq
    have hsq : n ≤ H ^ 2 := by exact_mod_cast hHsq
    by_contra! he
    exact (Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)).not_ge (hn'.trans hsq)
  have hsub : J ⊆ Ioc (a - 1) (a - 1 + H) := by
    intro m hm
    have ham : a ≤ m := min'_le J _ hm
    obtain ⟨_, hmx, _, hmu⟩ := mem m hm
    have hlt := (frequency_span hnR ha1 ham hmu hax.1 hmx.2).trans_lt
      (show 8 * (n : ℝ) / R < (H : ℝ) from lt_of_lt_of_le
        (div_lt_div_of_pos_right (by linarith : 8 * (n : ℝ) < 9 * n) hR') (Nat.le_ceil _))
    have : m < H + a := by exact_mod_cast (sub_lt_iff_lt_add.mp hlt)
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hb (m : ℕ) (hm : m ∈ J) : primeWeight η n m ≤ vonMangoldt m * (2 / n) := by
    have hs := (mem m hm).2.2.1
    have hroot : (n : ℝ) ≤ 2 * sqrt m := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg m), sqrt_nonneg (m : ℝ)]
    have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.lt_of_succ_le (mem m hm).1
    unfold primeWeight
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
    rw [div_le_div_iff₀ (by positivity) hn'R]
    exact (mul_le_of_le_one_left hn'R.le (hη _)).trans hroot
  calc
    _ ≤ ∑ m ∈ J, vonMangoldt m * (2 / n) := sum_le_sum hb
    _ = (∑ m ∈ J, vonMangoldt m) * (2 / n) := by rw [sum_mul]
    _ ≤ 100 * (H : ℝ) * (2 / n) :=
      mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ ↦ vonMangoldt_nonneg)).trans (hH₀ H hH₀' (a - 1) hHa hH6)) (by positivity)
    _ ≤ 100 * (10 * n / R) * (2 / n) := by gcongr
    _ = 2000 / R := by field_simp; ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_frequency_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_frequency_mass
