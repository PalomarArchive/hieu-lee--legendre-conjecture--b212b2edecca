module

public import LegendreConjecture.DeletionBarrier
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A spectral barrier for prime mass between squares

Symmetric relocation clears a sparse family of square intervals. It preserves mass at each
scale, and its Dirichlet series correction is holomorphic on `Re s > -1/2`. The correction is
quadratically bounded on every closed half-plane strictly inside that domain.
-/

@[expose] public section

namespace LegendreConjecture

open Filter Finset Asymptotics
open scoped Asymptotics Topology

/-- The open square interval at scale `2 ^ k`, active from level two onwards. -/
def relocationCell (k : ℕ) : Finset ℕ :=
  if 2 ≤ k then Ioo ((2 ^ k) ^ 2) ((2 ^ k + 1) ^ 2) else ∅

/-- The distance of each of the two translations at level `k`. -/
def relocationShift (k : ℕ) : ℕ := 2 * 2 ^ k

/-- The square interval covering the source and both destinations at one level. -/
private def relocationSupport (k : ℕ) : Finset ℕ :=
  Ico ((2 ^ k - 1) ^ 2) ((2 ^ k + 2) ^ 2)

/-- The change at level `k`. Each source loses its weight and sends half to each destination. -/
noncomputable def relocationStep (a : ℕ → ℝ) (k m : ℕ) : ℝ :=
  (if m + relocationShift k ∈ relocationCell k then a (m + relocationShift k) / 2 else 0) +
    (if relocationShift k ≤ m ∧ m - relocationShift k ∈ relocationCell k then
      a (m - relocationShift k) / 2 else 0) -
    (if m ∈ relocationCell k then a m else 0)

/-- The weight after symmetric relocation from all active dyadic cells. -/
noncomputable def relocateDyadic (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  a m + ∑ k ∈ range (m + 1), relocationStep a k m

private theorem relocationCell_level {k p : ℕ} (hp : p ∈ relocationCell k) : 2 ≤ k := by
  by_contra! hk
  simp [relocationCell, hk.not_ge] at hp

private theorem relocationCell_pos {k p : ℕ} (hp : p ∈ relocationCell k) :
    4 ≤ (2 : ℕ) ^ k :=
  Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (relocationCell_level hp)

private theorem relocationCell_bounds {k p : ℕ} (hp : p ∈ relocationCell k) :
    (2 ^ k : ℕ) ^ 2 < p ∧ p ≤ (2 ^ k : ℕ) ^ 2 + relocationShift k := by
  have h := mem_Ioo.mp (show p ∈ Ioo ((2 ^ k) ^ 2) ((2 ^ k + 1) ^ 2) by
    simpa [relocationCell, relocationCell_level hp] using hp)
  have he : ((2 : ℕ) ^ k + 1) ^ 2 = (2 ^ k : ℕ) ^ 2 + relocationShift k + 1 := by
    unfold relocationShift
    ring
  rw [he] at h
  exact ⟨h.1, by omega⟩

private theorem relocationShift_le_source {k p : ℕ} (hp : p ∈ relocationCell k) :
    relocationShift k ≤ p := by
  have hb : 2 ≤ (2 : ℕ) ^ k := (by decide : 2 ≤ 4).trans (relocationCell_pos hp)
  have hmul := Nat.mul_le_mul_right ((2 : ℕ) ^ k) hb
  exact hmul.trans (by simpa only [pow_two] using (relocationCell_bounds hp).1.le)

private theorem relocationStep_eq_sum (a : ℕ → ℝ) (k m : ℕ) :
    relocationStep a k m = ∑ p ∈ relocationCell k,
      ((if p - relocationShift k = m then a p / 2 else 0) +
        (if p + relocationShift k = m then a p / 2 else 0) -
        (if p = m then a p else 0)) := by
  classical
  have hl :
      (∑ p ∈ relocationCell k, if p - relocationShift k = m then a p / 2 else 0) =
        if m + relocationShift k ∈ relocationCell k then a (m + relocationShift k) / 2 else 0 := by
    rw [← sum_ite_eq' (relocationCell k) (m + relocationShift k) (fun p ↦ a p / 2)]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp' := relocationShift_le_source hp
    simp only [show (p - relocationShift k = m) ↔ (p = m + relocationShift k) by omega]
  have hr :
      (∑ p ∈ relocationCell k, if p + relocationShift k = m then a p / 2 else 0) =
        if relocationShift k ≤ m ∧ m - relocationShift k ∈ relocationCell k then
          a (m - relocationShift k) / 2 else 0 := by
    by_cases hm : relocationShift k ≤ m
    · simp only [hm, true_and]
      rw [← sum_ite_eq' (relocationCell k) (m - relocationShift k) (fun p ↦ a p / 2)]
      refine sum_congr rfl fun p _ ↦ ?_
      simp only [show (p + relocationShift k = m) ↔ (p = m - relocationShift k) by omega]
    · simp only [hm, false_and, ite_false]
      refine sum_eq_zero fun p _ ↦ ?_
      rw [ite_eq_right (by omega)]
  rw [relocationStep, sum_sub_distrib, sum_add_distrib, hl, hr, sum_ite_eq']

private theorem relocationCell_destinations {k p : ℕ} (hp : p ∈ relocationCell k) :
    ((2 ^ k - 1 : ℕ) ^ 2 ≤ p - relocationShift k ∧
      p - relocationShift k ≤ (2 ^ k : ℕ) ^ 2) ∧
    (((2 ^ k + 1 : ℕ) ^ 2 ≤ p + relocationShift k) ∧
      p + relocationShift k < (2 ^ k + 2 : ℕ) ^ 2 ∧
      p + relocationShift k ≤ (2 ^ k + 2 : ℕ) ^ 2 - 4) := by
  obtain ⟨hl, hu⟩ := relocationCell_bounds hp
  have hb := relocationCell_pos hp
  obtain ⟨b, hbe⟩ : ∃ b : ℕ, (2 : ℕ) ^ k = b + 1 := ⟨2 ^ k - 1, by omega⟩
  unfold relocationShift at hu ⊢
  rw [hbe] at hl hu ⊢
  simp only [Nat.add_sub_cancel] at *
  ring_nf at hl hu ⊢
  omega

private theorem relocationSupport_points {k p : ℕ} (hp : p ∈ relocationCell k) :
    p - relocationShift k ∈ relocationSupport k ∧ p + relocationShift k ∈ relocationSupport k ∧
      p ∈ relocationSupport k := by
  obtain ⟨⟨hl, hls⟩, hrs, hr, _⟩ := relocationCell_destinations hp
  have hleft : p - relocationShift k ≤ p := Nat.sub_le ..
  have hright : p ≤ p + relocationShift k := Nat.le_add_right ..
  exact ⟨mem_Ico.mpr ⟨hl, lt_of_le_of_lt (hleft.trans hright) hr⟩,
    mem_Ico.mpr ⟨hl.trans (hleft.trans hright), hr⟩,
    mem_Ico.mpr ⟨hl.trans hleft, hright.trans_lt hr⟩⟩

private theorem relocationSupport_order {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) :
    (2 ^ i : ℕ) + 2 ≤ 2 ^ j - 1 := by
  have hb : 4 ≤ (2 : ℕ) ^ i := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
  have hj : (2 : ℕ) ^ (i + 1) ≤ 2 ^ j :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hij)
  rw [pow_succ] at hj
  omega

private theorem relocationSupport_unique {i j m : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hmi : m ∈ relocationSupport i) (hmj : m ∈ relocationSupport j) : i = j := by
  have horder {k l : ℕ} (hk : 2 ≤ k) (hkl : k < l)
      (hmk : m ∈ relocationSupport k) (hml : m ∈ relocationSupport l) : False :=
    ((mem_Ico.mp hmk).2.not_ge
      ((Nat.pow_le_pow_left (relocationSupport_order hk hkl) 2).trans (mem_Ico.mp hml).1))
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (horder hi hij hmi hmj).elim
  · exact hij
  · exact (horder hj hij hmj hmi).elim

private theorem relocationSupport_level_le {k m : ℕ} (hm : m ∈ relocationSupport k) : k ≤ m := by
  have hb : (2 : ℕ) ^ k - 1 ≤ m := by
    have hl := (mem_Ico.mp hm).1
    have hsq (b : ℕ) : b ≤ b ^ 2 := by
      cases b with
      | zero => simp
      | succ b => rw [pow_two]; nlinarith
    exact (hsq _).trans hl
  have hk := Nat.lt_two_pow_self (n := k)
  omega

private theorem relocationStep_eq_zero_of_not_mem (a : ℕ → ℝ) {k m : ℕ}
    (hm : m ∉ relocationSupport k) : relocationStep a k m = 0 := by
  rw [relocationStep_eq_sum]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hl, hr, hc⟩ := relocationSupport_points hp
  have hne {q : ℕ} (hq : q ∈ relocationSupport k) : q ≠ m :=
    fun h ↦ hm (h ▸ hq)
  simp [hne hl, hne hr, hne hc]

private theorem relocationStep_eq_zero_of_lt (a : ℕ → ℝ) {k m : ℕ} (hk : k < 2) :
    relocationStep a k m = 0 := by
  simp [relocationStep, relocationCell, hk.not_ge]

private theorem relocationStep_nonzero {a : ℕ → ℝ} {k m : ℕ} (h : relocationStep a k m ≠ 0) :
    2 ≤ k ∧ m ∈ relocationSupport k :=
  ⟨le_of_not_gt fun hk ↦ h (relocationStep_eq_zero_of_lt a hk),
    by by_contra hm; exact h (relocationStep_eq_zero_of_not_mem a hm)⟩

private theorem relocateDyadic_on_support (a : ℕ → ℝ) {k m : ℕ} (hk : 2 ≤ k)
    (hm : m ∈ relocationSupport k) : relocateDyadic a m = a m + relocationStep a k m := by
  rw [relocateDyadic, sum_eq_single_of_mem k (mem_range.mpr (by
    have := relocationSupport_level_le hm
    omega))]
  intro l _ hl
  by_contra h
  obtain ⟨hl2, hml⟩ := relocationStep_nonzero h
  exact hl (relocationSupport_unique hl2 hk hml hm)

private theorem relocateDyadic_outside_support (a : ℕ → ℝ) {m : ℕ}
    (hm : ∀ k, 2 ≤ k → m ∉ relocationSupport k) : relocateDyadic a m = a m := by
  rw [relocateDyadic, sum_eq_zero, add_zero]
  intro k _
  by_contra h
  exact (hm k (relocationStep_nonzero h).1) (relocationStep_nonzero h).2

private theorem relocationStep_on_cell (a : ℕ → ℝ) {k m : ℕ} (hm : m ∈ relocationCell k) :
    relocationStep a k m = -a m := by
  have hmb := relocationCell_bounds hm
  have hright : m < (2 ^ k + 1 : ℕ) ^ 2 := (mem_Ioo.mp (by
    simpa [relocationCell, relocationCell_level hm] using hm)).2
  rw [relocationStep_eq_sum, sum_eq_single_of_mem m hm]
  · have h := relocationCell_destinations hm
    simp only [ne_of_lt (h.1.2.trans_lt hmb.1), ne_of_gt (hright.trans_le h.2.1),
      ite_false, ite_true, add_zero, zero_sub]
  intro p hp hpm
  have h := relocationCell_destinations hp
  simp [ne_of_lt (h.1.2.trans_lt hmb.1), ne_of_gt (hright.trans_le h.2.1), hpm]

/-- Symmetric relocation preserves nonnegativity. -/
theorem relocateDyadic_nonneg {a : ℕ → ℝ} (ha : 0 ≤ a) : 0 ≤ relocateDyadic a := by
  intro m
  change 0 ≤ relocateDyadic a m
  by_cases h : ∃ k, 2 ≤ k ∧ m ∈ relocationSupport k
  · obtain ⟨k, hk, hm⟩ := h
    rw [relocateDyadic_on_support a hk hm]
    by_cases hc : m ∈ relocationCell k
    · rw [relocationStep_on_cell a hc, add_neg_cancel]
    simp only [relocationStep, hc, ite_false, sub_zero]
    refine add_nonneg (ha m) (add_nonneg ?_ ?_)
    all_goals
      split
      · exact div_nonneg (ha _) (by norm_num)
      · exact le_rfl
  · rw [relocateDyadic_outside_support a (fun k hk hm ↦ h ⟨k, hk, hm⟩)]
    exact ha m

/-- Every open square interval of dyadic index at least four is cleared by relocation. -/
theorem relocateDyadic_eq_zero {a : ℕ → ℝ} {k m : ℕ} (hk : 2 ≤ k)
    (hm : m ∈ Ioo ((2 ^ k) ^ 2) ((2 ^ k + 1) ^ 2)) : relocateDyadic a m = 0 := by
  have hc : m ∈ relocationCell k := by simpa [relocationCell, hk] using hm
  rw [relocateDyadic_on_support a hk (relocationSupport_points hc).2.2,
    relocationStep_on_cell a hc, add_neg_cancel]

/-- Infinitely many open square intervals are cleared. -/
theorem frequently_relocate_empty (a : ℕ → ℝ) :
    ∃ᶠ n : ℕ in atTop, ∀ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), relocateDyadic a m = 0 := by
  refine frequently_atTop.mpr fun N ↦ ⟨2 ^ (max N 2), ?_, fun _ hm ↦ ?_⟩
  · exact (le_max_left _ _).trans (Nat.lt_two_pow_self).le
  · exact relocateDyadic_eq_zero (le_max_right _ _) hm

private theorem sum_relocationStep_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → ℝ) (k : ℕ) (S : Finset ℕ) (f : ℕ → E) :
    ∑ m ∈ S, relocationStep a k m • f m =
      ∑ p ∈ relocationCell k,
        ((a p / 2) • (if p - relocationShift k ∈ S then f (p - relocationShift k) else 0) +
        (a p / 2) • (if p + relocationShift k ∈ S then f (p + relocationShift k) else 0) -
        a p • (if p ∈ S then f p else 0)) := by
  classical
  simp only [relocationStep_eq_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [add_smul, sub_smul, sum_sub_distrib, sum_add_distrib, ite_smul, zero_smul,
    sum_ite_eq, smul_ite, smul_zero]

/-- The signed change in the total weight at each level is zero. -/
theorem relocationStep_mass (a : ℕ → ℝ) (k : ℕ) :
    ∑' m, relocationStep a k m = 0 := by
  rw [tsum_eq_sum (s := relocationSupport k)
    (fun m hm ↦ relocationStep_eq_zero_of_not_mem a hm)]
  calc
    _ = ∑ m ∈ relocationSupport k, relocationStep a k m • (1 : ℝ) := by simp
    _ = 0 := by
      rw [sum_relocationStep_smul]
      refine sum_eq_zero fun p hp ↦ ?_
      obtain ⟨hl, hr, hc⟩ := relocationSupport_points hp
      simp [hl, hr, hc]

private theorem squareCell_index {n k m : ℕ} (hm : m ∈ Ioo (n ^ 2) ((n + 1) ^ 2))
    (hs : m ∈ relocationSupport k) : 2 ^ k - 1 ≤ n ∧ n < 2 ^ k + 2 := by
  obtain ⟨hl, hr⟩ := mem_Ioo.mp hm
  obtain ⟨hsl, hsr⟩ := mem_Ico.mp hs
  constructor
  · by_contra! h
    exact (hr.trans_le ((Nat.pow_le_pow_left (by omega) 2).trans hsl)).false
  · by_contra! h
    exact (hsr.trans_le ((Nat.pow_le_pow_left h 2).trans hl.le)).false

private theorem squareCell_subset_support {n k : ℕ} (hl : 2 ^ k - 1 ≤ n)
    (hr : n < 2 ^ k + 2) : Ioo (n ^ 2) ((n + 1) ^ 2) ⊆ relocationSupport k := by
  intro m hm
  obtain ⟨hml, hmr⟩ := mem_Ioo.mp hm
  exact mem_Ico.mpr ⟨(Nat.pow_le_pow_left hl 2).trans hml.le,
    hmr.trans_le (Nat.pow_le_pow_left (by omega) 2)⟩

private theorem squareCell_destinations_disjoint {n k p : ℕ} (hp : p ∈ relocationCell k) :
    ¬ (p - relocationShift k ∈ Ioo (n ^ 2) ((n + 1) ^ 2) ∧
      p + relocationShift k ∈ Ioo (n ^ 2) ((n + 1) ^ 2)) := by
  rintro ⟨hl, hr⟩
  obtain ⟨hlb, hrb⟩ := relocationCell_destinations hp
  have hn : n < (2 : ℕ) ^ k := by
    by_contra! h
    exact ((mem_Ioo.mp hl).1.not_ge (hlb.2.trans (Nat.pow_le_pow_left h 2)))
  exact (mem_Ioo.mp hr).2.not_ge
    ((Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 ^ k + 1) 2).trans hrb.1)

private theorem squareCell_relocationStep_le {a : ℕ → ℝ} (ha : 0 ≤ a) (k n : ℕ) :
    ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), relocationStep a k m ≤
      (∑ p ∈ relocationCell k, a p) / 2 := by
  calc
    _ = ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), relocationStep a k m • (1 : ℝ) := by simp
    _ ≤ _ := by
      rw [sum_relocationStep_smul, sum_div]
      refine sum_le_sum fun p hp ↦ ?_
      have h := squareCell_destinations_disjoint (n := n) hp
      have hpos : 0 ≤ a p := ha p
      simp only [smul_eq_mul]
      split_ifs at h ⊢ <;> simp_all <;> linarith

/-- An eventual linear bound on open square-interval mass survives relocation. -/
theorem massBound_relocateDyadic {a : ℕ → ℝ} {C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : MassBound a C) : MassBound (relocateDyadic a) (2 * C) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨max 1 (N + 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN : N + 1 ≤ n := (le_max_right _ _).trans hn
  by_cases hex : ∃ k, 2 ≤ k ∧ 2 ^ k - 1 ≤ n ∧ n < 2 ^ k + 2
  · obtain ⟨k, hk, hkl, hkr⟩ := hex
    have hN' : N ≤ (2 : ℕ) ^ k := by omega
    have hkn : (2 : ℕ) ^ k ≤ 2 * n := by omega
    have hhalf : (∑ p ∈ relocationCell k, a p) / 2 ≤ C * n := by
      have hm : ∑ p ∈ relocationCell k, a p ≤ C * ((2 ^ k : ℕ) : ℝ) := by
        simpa [relocationCell, hk] using hN (2 ^ k) hN'
      have hkn' : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hkn
      linarith only [hm, mul_le_mul_of_nonneg_left hkn' hC]
    calc
      _ = ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), (a m + relocationStep a k m) := by
        refine sum_congr rfl fun m hm ↦ ?_
        exact relocateDyadic_on_support a hk (squareCell_subset_support hkl hkr hm)
      _ ≤ _ := by
        rw [sum_add_distrib]
        linarith only [hN n (by omega), squareCell_relocationStep_le ha k n, hhalf]
  · calc
      _ = ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), a m := by
        refine sum_congr rfl fun m hm ↦ relocateDyadic_outside_support a fun k hk hs ↦ ?_
        exact hex ⟨k, hk, squareCell_index hm hs⟩
      _ ≤ _ := (hN n (by omega)).trans (by nlinarith only [hC, Nat.cast_nonneg (α := ℝ) n])

private theorem relocationCell_mass_uniform {a : ℕ → ℝ} {C : ℝ}
    (ha : 0 ≤ a) (h : MassBound a C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ∑ p ∈ relocationCell k, a p ≤ D * ((2 ^ k : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let B := ∑ m ∈ Iic ((N + 1) ^ 2), a m
  have hB : 0 ≤ B := sum_nonneg fun m _ ↦ ha m
  refine ⟨max C B, hB.trans (le_max_right _ _), fun k ↦ ?_⟩
  by_cases hk : 2 ≤ k
  · rw [relocationCell, ite_eq_left hk]
    by_cases hNk : N ≤ 2 ^ k
    · exact (hN _ hNk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc
      _ ≤ B := by
        refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ ha m
        exact mem_Iic.mpr ((mem_Ioo.mp hm).2.le.trans (Nat.pow_le_pow_left (by omega) 2))
      _ ≤ max C B := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (hB.trans (le_max_right _ _))
        (by exact_mod_cast Nat.one_le_pow k 2 (by decide))
  · rw [relocationCell, ite_eq_right hk, sum_empty]
    positivity

private theorem sum_relocateDyadic_sub (a : ℕ → ℝ) (x : ℕ) :
    (∑ m ∈ range (x + 1), relocateDyadic a m) - ∑ m ∈ range (x + 1), a m =
      ∑ k ∈ range (x + 1), ∑ m ∈ range (x + 1), relocationStep a k m := by
  rw [← sum_sub_distrib, sum_comm]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [relocateDyadic, add_sub_cancel_left]
  refine sum_subset (range_mono (mem_range.mp hm)) fun k _ hkm ↦ ?_
  by_contra h
  exact hkm (mem_range.mpr (Nat.lt_succ_of_le (relocationSupport_level_le
    (relocationStep_nonzero h).2)))

private theorem norm_partial_relocationStep_le {a : ℕ → ℝ} (ha : 0 ≤ a) (k x : ℕ) :
    ‖∑ m ∈ range (x + 1), relocationStep a k m‖ ≤ ∑ p ∈ relocationCell k, a p := by
  calc
    _ = ‖∑ m ∈ range (x + 1), relocationStep a k m • (1 : ℝ)‖ := by simp
    _ ≤ _ := by
      rw [sum_relocationStep_smul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hp0 : 0 ≤ a p := ha p
      simp only [smul_eq_mul]
      split_ifs <;> constructor <;> simp only [mul_one, mul_zero] <;> linarith only [hp0]

private theorem partial_relocationStep_eq_zero (a : ℕ → ℝ) {k x : ℕ}
    (hx : x < (2 ^ k - 1 : ℕ) ^ 2 ∨ (2 ^ k + 2 : ℕ) ^ 2 ≤ x) :
    ∑ m ∈ range (x + 1), relocationStep a k m = 0 := by
  rcases hx with h | h
  · refine sum_eq_zero fun m hm ↦ relocationStep_eq_zero_of_not_mem a fun hs ↦ ?_
    exact (Nat.le_of_lt_succ (mem_range.mp hm)).not_gt ((mem_Ico.mp hs).1.trans_lt' h)
  · rw [← relocationStep_mass a k, tsum_eq_sum (s := range (x + 1))]
    intro m hm
    exact relocationStep_eq_zero_of_not_mem a fun hs ↦
      hm (mem_range.mpr ((mem_Ico.mp hs).2.trans_le (h.trans (Nat.le_succ _))))

/-- The cumulative change due to relocation has square-root order. -/
theorem relocatedMass_isBigO {a : ℕ → ℝ} {C : ℝ} (ha : 0 ≤ a) (h : MassBound a C) :
    (fun x : ℕ ↦ (∑ m ∈ range (x + 1), relocateDyadic a m) -
      ∑ m ∈ range (x + 1), a m) =O[atTop] fun x : ℕ ↦ Real.sqrt x := by
  obtain ⟨D, hD, hmass⟩ := relocationCell_mass_uniform ha h
  apply IsBigO.of_bound (2 * D)
  refine Eventually.of_forall fun x ↦ ?_
  rw [sum_relocateDyadic_sub, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hex : ∃ k, 2 ≤ k ∧ x ∈ relocationSupport k
  · obtain ⟨k, hk, hx⟩ := hex
    have hsingle :
        ∑ j ∈ range (x + 1), ∑ m ∈ range (x + 1), relocationStep a j m =
          ∑ m ∈ range (x + 1), relocationStep a k m := by
      refine sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_of_le
        (relocationSupport_level_le hx))) fun j _ hj ↦ ?_
      by_cases hj2 : 2 ≤ j
      · apply partial_relocationStep_eq_zero
        by_contra! he
        exact hj (relocationSupport_unique hj2 hk (mem_Ico.mpr he) hx)
      · exact sum_eq_zero fun m _ ↦ relocationStep_eq_zero_of_lt a (lt_of_not_ge hj2)
    rw [hsingle]
    have hsqrt : 2 ^ k - 1 ≤ x.sqrt := Nat.le_sqrt'.mpr (mem_Ico.mp hx).1
    have hb : 2 ≤ (2 : ℕ) ^ k :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ k by omega)
    have hle : (2 : ℕ) ^ k ≤ 2 * x.sqrt := by omega
    calc
      _ ≤ ∑ p ∈ relocationCell k, a p := norm_partial_relocationStep_le ha k x
      _ ≤ D * ((2 ^ k : ℕ) : ℝ) := hmass k
      _ ≤ D * (2 * (x.sqrt : ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hD
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm D 2]
        exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity)
  · have hzero : ∑ k ∈ range (x + 1), ∑ m ∈ range (x + 1), relocationStep a k m = 0 := by
      refine sum_eq_zero fun k _ ↦ ?_
      by_cases hk : 2 ≤ k
      · apply partial_relocationStep_eq_zero
        by_contra! he
        exact hex ⟨k, hk, mem_Ico.mpr he⟩
      · exact sum_eq_zero fun m _ ↦ relocationStep_eq_zero_of_lt a (lt_of_not_ge hk)
    rw [hzero, norm_zero]
    positivity

open Complex

private theorem hasDerivAt_real_cpow {x : ℝ} (hx : 0 < x) (r : ℂ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x := by
  by_cases hr : r = 0
  · simp [hr, hasDerivAt_const]
  · exact hasDerivAt_ofReal_cpow_const hx.ne' hr

private theorem norm_cpow_sub_le {l x y : ℝ} (hl : 0 < l) (hlx : l ≤ x) (hxy : x ≤ y)
    (r : ℂ) (hr : r.re ≤ 1) :
    ‖(y : ℂ) ^ r - (x : ℂ) ^ r‖ ≤ ‖r‖ * l ^ (r.re - 1) * (y - x) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun v : ℝ ↦ r * (v : ℂ) ^ (r - 1))
    (fun v hv ↦ (hasDerivAt_real_cpow (hl.trans_le (hlx.trans hv.1)) r).hasDerivWithinAt)
    (fun v hv ↦ ?_) y ⟨hxy, le_rfl⟩
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hl.trans_le (hlx.trans hv.1)),
    sub_re, one_re]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hl (hlx.trans hv.1) (sub_nonpos.mpr hr)) (norm_nonneg _)

/-- Two real translations of a complex power have a second-order cancellation. -/
theorem norm_cpow_second_difference_le {t h : ℝ} (hh : 0 < h) (ht : h < t)
    (s : ℂ) (hs : -2 ≤ s.re) :
    ‖((t - h : ℝ) : ℂ) ^ (-s) + ((t + h : ℝ) : ℂ) ^ (-s) - 2 * (t : ℂ) ^ (-s)‖ ≤
      2 * h ^ 2 * ‖s‖ * ‖s + 1‖ * (t - h) ^ (-s.re - 2) := by
  let g (u : ℝ) := ((t - u : ℝ) : ℂ) ^ (-s) + ((t + u : ℝ) : ℂ) ^ (-s) -
    2 * (t : ℂ) ^ (-s)
  let g' (u : ℝ) := -s *
    (((t + u : ℝ) : ℂ) ^ (-s - 1) - ((t - u : ℝ) : ℂ) ^ (-s - 1))
  have hg₀ : g 0 = 0 := by simp [g, two_mul]
  have hd (u : ℝ) (hu : u ∈ Set.Icc 0 h) : HasDerivAt g (g' u) u := by
    have hl := (hasDerivAt_real_cpow (x := t - u) (by linarith [hu.2]) (-s)).comp_const_sub t u
    have hr := (hasDerivAt_real_cpow (x := t + u) (by linarith [hu.1]) (-s)).comp_const_add t u
    convert (hl.add hr).sub_const (2 * (t : ℂ) ^ (-s)) using 1
    · ring
  have hbound (u : ℝ) (hu : u ∈ Set.Ico 0 h) :
      ‖g' u‖ ≤ 2 * h * ‖s‖ * ‖s + 1‖ * (t - h) ^ (-s.re - 2) := by
    have he : (-s - 1).re - 1 = -s.re - 2 := by simp; ring
    have hnorm : ‖-s - 1‖ = ‖s + 1‖ := by rw [show -s - 1 = -(s + 1) by ring, norm_neg]
    have hdiff := norm_cpow_sub_le (sub_pos.mpr ht) (x := t - u) (y := t + u)
      (by linarith [hu.2]) (by linarith [hu.1]) (-s - 1)
      (by simp only [sub_re, neg_re, one_re]; linarith)
    rw [he, hnorm, show t + u - (t - u) = 2 * u by ring] at hdiff
    dsimp only [g']
    rw [norm_mul, norm_neg]
    calc
      _ ≤ ‖s‖ * (‖s + 1‖ * (t - h) ^ (-s.re - 2) * (2 * u)) :=
        mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
      _ = (2 * u) * (‖s‖ * ‖s + 1‖ * (t - h) ^ (-s.re - 2)) := by ring
      _ ≤ (2 * h) * (‖s‖ * ‖s + 1‖ * (t - h) ^ (-s.re - 2)) := by
        gcongr
        exact hu.2.le
      _ = _ := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu ↦ (hd u hu).hasDerivWithinAt) hbound h ⟨hh.le, le_rfl⟩
  rw [hg₀, sub_zero, sub_zero] at hmv
  simpa only [g, show 2 * h * ‖s‖ * ‖s + 1‖ * (t - h) ^ (-s.re - 2) * h =
    2 * h ^ 2 * ‖s‖ * ‖s + 1‖ * (t - h) ^ (-s.re - 2) by ring] using hmv

private theorem relocationSupport_lower {k m : ℕ} (hk : 2 ≤ k)
    (hm : m ∈ relocationSupport k) :
    ((2 : ℝ) ^ k) ^ 2 / 2 ≤ (m : ℝ) := by
  have h4 : (4 : ℕ) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hb : (4 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h4
  have he := (mem_Ico.mp hm).1
  have hcast : (((2 : ℕ) ^ k - 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast he
  rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
  nlinarith only [hcast, mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ (2 : ℝ) ^ k by positivity)]

private theorem relocationSupport_positive {k m : ℕ} (hk : 2 ≤ k)
    (hm : m ∈ relocationSupport k) : 0 < m := by
  exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < ((2 : ℝ) ^ k) ^ 2 / 2)
    (relocationSupport_lower hk hm))

/-- The contribution of one relocation level to the holomorphic correction. -/
private noncomputable def relocationCorrection (a : ℕ → ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ relocationCell k, (a p / 2) •
    (((p - relocationShift k : ℕ) : ℂ) ^ (-s) +
      ((p + relocationShift k : ℕ) : ℂ) ^ (-s) - 2 * (p : ℂ) ^ (-s))

private theorem differentiable_relocationCorrection (a : ℕ → ℝ) (k : ℕ) :
    Differentiable ℂ (relocationCorrection a k) := by
  intro s
  refine DifferentiableAt.fun_sum fun p hp ↦ ?_
  have hpow (m : ℕ) (hm : m ∈ relocationSupport k) :
      DifferentiableAt ℂ (fun z : ℂ ↦ (m : ℂ) ^ (-z)) s := by
    have hne := (relocationSupport_positive (relocationCell_level hp) hm).ne'
    exact ((hasDerivAt_neg' s).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hne))).differentiableAt
  obtain ⟨hl, hr, hc⟩ := relocationSupport_points hp
  exact ((hpow _ hl).add (hpow _ hr) |>.sub ((hpow _ hc).const_mul 2)).const_smul (a p / 2 : ℝ)

private theorem dyadic_rpow (k : ℕ) (d r : ℝ) :
    ((2 : ℝ) ^ k) ^ d * (((2 : ℝ) ^ k) ^ 2 / 2) ^ r =
      (1 / 2 : ℝ) ^ r * ((2 : ℝ) ^ (d + 2 * r)) ^ k := by
  have hb : 0 < ((2 : ℝ) ^ k) := by positivity
  rw [show ((2 : ℝ) ^ k) ^ 2 / 2 = ((2 : ℝ) ^ k) ^ 2 * (1 / 2) by ring,
    Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.rpow_natCast_mul hb.le 2, Nat.cast_ofNat, ← mul_assoc, ← Real.rpow_add hb,
    mul_comm, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) k,
    mul_comm (k : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

private theorem norm_relocationCorrection_le {a : ℕ → ℝ} {D σ : ℝ} (ha : 0 ≤ a)
    (hmass : ∀ k : ℕ, ∑ p ∈ relocationCell k, a p ≤ D * ((2 ^ k : ℕ) : ℝ))
    (hσ : -1 / 2 < σ) {s : ℂ} (hs : σ ≤ s.re) (k : ℕ) :
    ‖relocationCorrection a k s‖ ≤
      (4 * D * (1 / 2 : ℝ) ^ (-σ - 2) * ((2 : ℝ) ^ (-1 - 2 * σ)) ^ k) *
        (1 + ‖s‖) ^ 2 := by
  let b : ℝ := 2 ^ k
  let h : ℝ := relocationShift k
  have hh : h = 2 * b := by simp [h, b, relocationShift]
  have hpoly : ‖s‖ * ‖s + 1‖ ≤ (1 + ‖s‖) ^ 2 := by
    rw [pow_two]
    apply mul_le_mul (by linarith [norm_nonneg s]) _ (norm_nonneg _) (by positivity)
    simpa [add_comm] using norm_add_le s (1 : ℂ)
  calc
    _ ≤ ∑ p ∈ relocationCell k, a p * (h ^ 2 * (b ^ 2 / 2) ^ (-σ - 2) * (1 + ‖s‖) ^ 2) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
      have hk := relocationCell_level hp
      have h4 : (4 : ℝ) ≤ b := by
        dsimp [b]
        exact_mod_cast relocationCell_pos hp
      have hl := relocationSupport_lower hk (relocationSupport_points hp).1
      have hp' := relocationShift_le_source hp
      rw [Nat.cast_sub hp'] at hl
      have hl' : b ^ 2 / 2 ≤ (p : ℝ) - h := hl
      have hbase : 1 ≤ b ^ 2 / 2 := by nlinarith only [h4, sq_nonneg (b - 4)]
      have hpow : ((p : ℝ) - h) ^ (-s.re - 2) ≤ (b ^ 2 / 2) ^ (-σ - 2) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hl' (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le hbase (by linarith))
      have hdiff := norm_cpow_second_difference_le (h := h) (t := (p : ℝ))
        (by rw [hh]; positivity) (by linarith) s (by linarith)
      have hcast₁ : (((p : ℝ) - h : ℝ) : ℂ) = ((p - relocationShift k : ℕ) : ℂ) := by
        simp only [h, Complex.ofReal_sub, Complex.ofReal_natCast, Nat.cast_sub hp']
      have hcast₂ : (((p : ℝ) + h : ℝ) : ℂ) = ((p + relocationShift k : ℕ) : ℂ) := by
        simp only [h, Complex.ofReal_add, Complex.ofReal_natCast, Nat.cast_add]
      rw [hcast₁, hcast₂, Complex.ofReal_natCast] at hdiff
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ha p) (by norm_num))]
      calc
        _ ≤ a p / 2 * (2 * h ^ 2 * ‖s‖ * ‖s + 1‖ * ((p : ℝ) - h) ^ (-s.re - 2)) :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg (ha p) (by norm_num))
        _ = a p * (h ^ 2 * (((p : ℝ) - h) ^ (-s.re - 2) * (‖s‖ * ‖s + 1‖))) := by ring
        _ ≤ _ := by
          rw [mul_assoc (h ^ 2)]
          gcongr
          exact ha p
    _ ≤ (D * b) * (h ^ 2 * (b ^ 2 / 2) ^ (-σ - 2) * (1 + ‖s‖) ^ 2) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [b] using hmass k) (by positivity)
    _ = (4 * D * (b ^ (3 : ℝ) * (b ^ 2 / 2) ^ (-σ - 2))) * (1 + ‖s‖) ^ 2 := by
      rw [hh, show b ^ (3 : ℝ) = b ^ (3 : ℕ) by exact Real.rpow_natCast b 3]
      ring
    _ = _ := by
      rw [show b ^ (3 : ℝ) * (b ^ 2 / 2) ^ (-σ - 2) =
        (1 / 2 : ℝ) ^ (-σ - 2) * ((2 : ℝ) ^ (-1 - 2 * σ)) ^ k by
          rw [dyadic_rpow, show (3 : ℝ) + 2 * (-σ - 2) = -1 - 2 * σ by ring]]
      ring

private theorem summable_relocationMajorant {σ : ℝ} (hσ : -1 / 2 < σ) :
    Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-1 - 2 * σ)) ^ k) :=
  summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

/-- The correction sums the Dirichlet contributions of the individual levels. -/
private noncomputable def spectralCorrection (a : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' k, relocationCorrection a k s

private theorem differentiableOn_spectralCorrection {a : ℕ → ℝ} {D : ℝ} (ha : 0 ≤ a)
    (hD : 0 ≤ D) (hmass : ∀ k : ℕ, ∑ p ∈ relocationCell k, a p ≤ D * ((2 ^ k : ℕ) : ℝ)) :
    DifferentiableOn ℂ (spectralCorrection a) {s | -1 / 2 < s.re} := by
  intro s hs
  obtain ⟨σ, hσ, hσs⟩ := exists_between (show -1 / 2 < s.re from hs)
  let U : Set ℂ := {z | σ < z.re ∧ ‖z‖ < ‖s‖ + 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨hσs, by linarith⟩
  let M : ℝ := 4 * D * (1 / 2 : ℝ) ^ (-σ - 2)
  have hdiff : DifferentiableOn ℂ (spectralCorrection a) U :=
    differentiableOn_tsum_of_summable_norm
      (((summable_relocationMajorant hσ).mul_left M).mul_right ((1 + (‖s‖ + 1)) ^ 2))
      (fun k ↦ (differentiable_relocationCorrection a k).differentiableOn) hU
      (fun k z hz ↦ (norm_relocationCorrection_le ha hmass hσ hz.1.le k).trans (by
        have hz' : ‖z‖ < ‖s‖ + 1 := hz.2
        dsimp [M]
        gcongr))
  exact (hdiff.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

private theorem spectralCorrection_growth {a : ℕ → ℝ} {D : ℝ} (ha : 0 ≤ a)
    (hmass : ∀ k : ℕ, ∑ p ∈ relocationCell k, a p ≤ D * ((2 ^ k : ℕ) : ℝ)) :
    ∀ σ : ℝ, -1 / 2 < σ → ∃ K : ℝ, ∀ s : ℂ, σ ≤ s.re →
      ‖spectralCorrection a s‖ ≤ K * (1 + ‖s‖) ^ 2 := by
  intro σ hσ
  let M : ℝ := 4 * D * (1 / 2 : ℝ) ^ (-σ - 2)
  let q : ℝ := (2 : ℝ) ^ (-1 - 2 * σ)
  refine ⟨∑' k : ℕ, M * q ^ k, fun s hs ↦ ?_⟩
  exact tsum_of_norm_bounded
    (((summable_relocationMajorant hσ).mul_left M).hasSum.mul_right ((1 + ‖s‖) ^ 2))
    (norm_relocationCorrection_le ha hmass hσ hs)

private theorem norm_relocationStep_sum_le {a : ℕ → ℝ} (ha : 0 ≤ a) (k : ℕ) :
    ∑ m ∈ relocationSupport k, ‖relocationStep a k m‖ ≤
      2 * ∑ p ∈ relocationCell k, a p := by
  calc
    _ ≤ ∑ m ∈ relocationSupport k, ∑ p ∈ relocationCell k,
        ((if p - relocationShift k = m then a p / 2 else 0) +
          (if p + relocationShift k = m then a p / 2 else 0) +
          (if p = m then a p else 0)) := by
      refine sum_le_sum fun m _ ↦ ?_
      rw [relocationStep_eq_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
      let l : ℝ := if p - relocationShift k = m then a p / 2 else 0
      let r : ℝ := if p + relocationShift k = m then a p / 2 else 0
      let c : ℝ := if p = m then a p else 0
      have hhalf : 0 ≤ a p / 2 := div_nonneg (ha p) (by norm_num)
      have hl : 0 ≤ l := by
        dsimp [l]
        split
        · exact hhalf
        · exact le_rfl
      have hr : 0 ≤ r := by
        dsimp [r]
        split
        · exact hhalf
        · exact le_rfl
      have hc : 0 ≤ c := by
        dsimp [c]
        split
        · exact ha p
        · exact le_rfl
      change ‖l + r - c‖ ≤ l + r + c
      simpa only [Real.norm_of_nonneg (add_nonneg hl hr), Real.norm_of_nonneg hc] using
        norm_sub_le (l + r) c
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hl, hr, hc⟩ := relocationSupport_points hp
      simp only [sum_add_distrib, sum_ite_eq, hl, hr, hc, ite_true]
      ring

/-- A level's weighted contribution at a single index of the Dirichlet series. -/
private noncomputable def relocationTerm (a : ℕ → ℝ) (s : ℂ) (k m : ℕ) : ℂ :=
  relocationStep a k m • ((m : ℂ) ^ (-s))

private theorem relocationTerm_eq_zero (a : ℕ → ℝ) (s : ℂ) {k m : ℕ}
    (hm : m ∉ relocationSupport k) : relocationTerm a s k m = 0 := by
  simp [relocationTerm, relocationStep_eq_zero_of_not_mem a hm]

private theorem tsum_relocationTerm (a : ℕ → ℝ) (s : ℂ) (k : ℕ) :
    ∑' m, relocationTerm a s k m = relocationCorrection a k s := by
  rw [tsum_eq_sum (s := relocationSupport k) (fun m hm ↦ relocationTerm_eq_zero a s hm)]
  unfold relocationTerm relocationCorrection
  rw [sum_relocationStep_smul]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hl, hr, hc⟩ := relocationSupport_points hp
  simp only [hl, hr, hc, ite_true, smul_add, smul_sub, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

private theorem summable_norm_relocationTerm_row (a : ℕ → ℝ) (s : ℂ) (k : ℕ) :
    Summable fun m ↦ ‖relocationTerm a s k m‖ :=
  (hasSum_sum_of_ne_finset_zero (s := relocationSupport k)
    fun m hm ↦ by rw [relocationTerm_eq_zero a s hm, norm_zero]).summable

private theorem tsum_norm_relocationTerm_le {a : ℕ → ℝ} {D : ℝ} (ha : 0 ≤ a)
    (hD : 0 ≤ D) (hmass : ∀ k : ℕ, ∑ p ∈ relocationCell k, a p ≤ D * ((2 ^ k : ℕ) : ℝ))
    {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    ∑' m, ‖relocationTerm a s k m‖ ≤ 4 * D * (1 / 2 : ℝ) ^ k := by
  by_cases hk : 2 ≤ k
  · let b : ℝ := (2 : ℝ) ^ k
    calc
      _ = ∑ m ∈ relocationSupport k, ‖relocationTerm a s k m‖ :=
        tsum_eq_sum (fun m hm ↦ by rw [relocationTerm_eq_zero a s hm, norm_zero])
      _ ≤ ∑ m ∈ relocationSupport k, ‖relocationStep a k m‖ * (b ^ 2 / 2) ^ (-1 : ℝ) := by
        refine sum_le_sum fun m hm ↦ ?_
        have hpos := relocationSupport_positive hk hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hpos
        have hbound : (m : ℝ) ^ (-s.re) ≤ (b ^ 2 / 2) ^ (-1 : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)).trans
            (Real.rpow_le_rpow_of_nonpos (by positivity) (relocationSupport_lower hk hm)
              (by norm_num))
        rw [relocationTerm, norm_smul, norm_natCast_cpow_of_pos hpos, neg_re]
        exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ ≤ (2 * (D * b)) * (b ^ 2 / 2) ^ (-1 : ℝ) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((norm_relocationStep_sum_le ha k).trans (by
            gcongr
            simpa [b] using hmass k)) (by positivity)
      _ = _ := by
        rw [show 2 * (D * b) = 2 * D * b by ring, mul_assoc,
          show b * (b ^ 2 / 2) ^ (-1 : ℝ) = b ^ (1 : ℝ) * (b ^ 2 / 2) ^ (-1 : ℝ) by
            rw [Real.rpow_one], dyadic_rpow]
        norm_num [Real.rpow_neg_one]
        ring
  · simp only [relocationTerm, relocationStep_eq_zero_of_lt a (lt_of_not_ge hk), zero_smul,
      norm_zero, tsum_zero]
    positivity

private theorem summable_relocationTerm {a : ℕ → ℝ} {D : ℝ} (ha : 0 ≤ a)
    (hD : 0 ≤ D) (hmass : ∀ k : ℕ, ∑ p ∈ relocationCell k, a p ≤ D * ((2 ^ k : ℕ) : ℝ))
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun km : ℕ × ℕ ↦ relocationTerm a s km.1 km.2) := by
  apply summable_norm_iff.mp
  apply (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
  exact ⟨summable_norm_relocationTerm_row a s,
    (summable_geometric_two.mul_left (4 * D)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (tsum_norm_relocationTerm_le ha hD hmass hs)⟩

private theorem relocationTerm_at_zero (a : ℕ → ℝ) (s : ℂ) (k : ℕ) :
    relocationTerm a s k 0 = 0 := by
  by_cases hk : 2 ≤ k
  · exact relocationTerm_eq_zero a s (fun h ↦ (relocationSupport_positive hk h).false)
  · simp [relocationTerm, relocationStep_eq_zero_of_lt a (lt_of_not_ge hk)]

private theorem term_relocateDyadic (a : ℕ → ℝ) (s : ℂ) (m : ℕ) :
    LSeries.term (fun n ↦ (relocateDyadic a n : ℂ)) s m =
      LSeries.term (fun n ↦ (a n : ℂ)) s m + ∑' k, relocationTerm a s k m := by
  by_cases hm : m = 0
  · subst m
    simp [relocationTerm_at_zero]
  rw [tsum_eq_sum (s := range (m + 1))]
  · simp only [LSeries.term_of_ne_zero hm, relocateDyadic, Complex.ofReal_add, Complex.ofReal_sum,
      relocationTerm, Complex.real_smul, cpow_neg, div_eq_mul_inv, add_mul, sum_mul]
  · intro k hk
    exact relocationTerm_eq_zero a s (fun h ↦ hk
      (mem_range.mpr (Nat.lt_succ_of_le (relocationSupport_level_le h))))

private theorem LSeries_relocateDyadic_eq {a : ℕ → ℝ} {D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hmass : ∀ k : ℕ, ∑ p ∈ relocationCell k, a p ≤ D * ((2 ^ k : ℕ) : ℝ))
    {s : ℂ} (hs : 1 < s.re) (haS : LSeriesSummable (fun n ↦ (a n : ℂ)) s) :
    LSeries (fun n ↦ (relocateDyadic a n : ℂ)) s =
      LSeries (fun n ↦ (a n : ℂ)) s + spectralCorrection a s := by
  have hsum := summable_relocationTerm ha hD hmass hs
  change ∑' m, LSeries.term (fun n ↦ (relocateDyadic a n : ℂ)) s m = _
  simp_rw [term_relocateDyadic]
  have hcol : Summable (fun m : ℕ ↦ ∑' k, relocationTerm a s k m) := hsum.prod_symm.prod
  have hcomm : (∑' m, ∑' k, relocationTerm a s k m) =
      ∑' k, ∑' m, relocationTerm a s k m :=
    Summable.tsum_comm (f := fun k m : ℕ ↦ relocationTerm a s k m) hsum
  rw [haS.tsum_add hcol, hcomm]
  simp only [LSeries, spectralCorrection, tsum_relocationTerm]

/-- Relocation preserves absolute convergence of the Dirichlet series on `Re s > 1`. -/
theorem LSeriesSummable_relocateDyadic {a : ℕ → ℝ} {C : ℝ} (ha : 0 ≤ a) (h : MassBound a C)
    {s : ℂ} (hs : 1 < s.re) (haS : LSeriesSummable (fun n ↦ (a n : ℂ)) s) :
    LSeriesSummable (fun n ↦ (relocateDyadic a n : ℂ)) s := by
  obtain ⟨D, hD, hmass⟩ := relocationCell_mass_uniform ha h
  have hcol : Summable (fun m : ℕ ↦ ∑' k, relocationTerm a s k m) :=
    (summable_relocationTerm ha hD hmass hs).prod_symm.prod
  change Summable (LSeries.term (fun n ↦ (relocateDyadic a n : ℂ)) s)
  rw [funext (term_relocateDyadic a s)]
  exact haS.add hcol

/-- Relocation changes the Dirichlet series by a holomorphic function of quadratic growth
on closed half-planes strictly to the right of `Re s = -1/2`. -/
theorem spectral_relocateDyadic {a : ℕ → ℝ} {C : ℝ} (ha : 0 ≤ a) (h : MassBound a C)
    (haS : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (a n : ℂ)) s) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | -1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (relocateDyadic a n : ℂ)) s =
        LSeries (fun n ↦ (a n : ℂ)) s + F s) ∧
      (∀ σ : ℝ, -1 / 2 < σ → ∃ K : ℝ, ∀ s : ℂ, σ ≤ s.re →
        ‖F s‖ ≤ K * (1 + ‖s‖) ^ 2) := by
  obtain ⟨D, hD, hmass⟩ := relocationCell_mass_uniform ha h
  exact ⟨spectralCorrection a, differentiableOn_spectralCorrection ha hD hmass,
    fun s hs ↦ LSeries_relocateDyadic_eq ha hD hmass hs (haS s hs),
    spectralCorrection_growth ha hmass⟩

/-- Relocated von Mangoldt weights have the same meromorphic singularities as the negative
logarithmic derivative of zeta on `Re s > -1/2`, via a holomorphic correction. -/
theorem spectral_vonMangoldt :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | -1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re →
        LSeries (fun n ↦ (relocateDyadic ArithmeticFunction.vonMangoldt n : ℂ)) s =
          -deriv riemannZeta s / riemannZeta s + F s) ∧
      (∀ σ : ℝ, -1 / 2 < σ → ∃ K : ℝ, ∀ s : ℂ, σ ≤ s.re →
        ‖F s‖ ≤ K * (1 + ‖s‖) ^ 2) := by
  obtain ⟨F, hF, heq, hgrow⟩ := spectral_relocateDyadic
    (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg) massBound_vonMangoldt
    (fun _ hs ↦ ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
  refine ⟨F, hF, fun s hs ↦ ?_, hgrow⟩
  rw [heq s hs, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

/-- Two weights are spectrally equivalent if both Dirichlet series converge absolutely on
`Re s > 1` and differ there by a holomorphic function on `Re s > -1/2` with quadratic growth on
interior closed half-planes. -/
def SpectrallyEquivalent (a b : ℕ → ℝ) : Prop :=
  (∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (a n : ℂ)) s) ∧
  (∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (b n : ℂ)) s) ∧
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | -1 / 2 < s.re} ∧
    (∀ σ : ℝ, -1 / 2 < σ → ∃ K : ℝ, ∀ s : ℂ, σ ≤ s.re →
      ‖F s‖ ≤ K * (1 + ‖s‖) ^ 2) ∧
    ∀ s : ℂ, 1 < s.re →
      LSeries (fun n ↦ (a n : ℂ)) s = LSeries (fun n ↦ (b n : ℂ)) s + F s

/-- A spectrally equivalent nonnegative weight can preserve the mass bounds and still carry
zero weight in infinitely many open square intervals. -/
theorem spectral_barrier :
    ∃ a : ℕ → ℝ, 0 ≤ a ∧ SpectrallyEquivalent a ArithmeticFunction.vonMangoldt ∧
      MassBound a 400 ∧
      ((fun x : ℕ ↦ (∑ m ∈ range (x + 1), a m) -
        ∑ m ∈ range (x + 1), ArithmeticFunction.vonMangoldt m) =O[atTop]
        fun x : ℕ ↦ Real.sqrt x) ∧
      (∃ᶠ n : ℕ in atTop, ∀ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), a m = 0) := by
  let Λ := ArithmeticFunction.vonMangoldt
  have ha : 0 ≤ (Λ : ℕ → ℝ) := fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨F, hF, heq, hgrow⟩ := spectral_relocateDyadic ha massBound_vonMangoldt
    (fun _ hs ↦ ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
  refine ⟨relocateDyadic Λ, relocateDyadic_nonneg ha,
    ⟨fun _ hs ↦ LSeriesSummable_relocateDyadic ha massBound_vonMangoldt hs
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hs),
      fun _ hs ↦ ArithmeticFunction.LSeriesSummable_vonMangoldt hs, F, hF, hgrow, heq⟩, ?_,
    relocatedMass_isBigO ha massBound_vonMangoldt, frequently_relocate_empty Λ⟩
  simpa only [show (2 * 200 : ℝ) = 400 by norm_num] using
    massBound_relocateDyadic ha (by norm_num) massBound_vonMangoldt

/-- Spectral equivalence and the square-interval mass bound do not imply eventual positive
prime mass for nonnegative weights. -/
theorem not_forall_prime_mass_of_spectrallyEquivalent :
    ¬ ∀ a : ℕ → ℝ, 0 ≤ a → MassBound a 400 →
      SpectrallyEquivalent a ArithmeticFunction.vonMangoldt →
      ∀ᶠ n : ℕ in atTop, 0 < primeMass a n := by
  intro h
  obtain ⟨a, ha, hs, hm, _, hf⟩ := spectral_barrier
  obtain ⟨n, hz, hn⟩ := (hf.and_eventually (h a ha hm hs)).exists
  have hzero : primeMass a n = 0 := sum_eq_zero fun p hp ↦
    hz p (mem_Ioo.mpr (mem_primesBetweenSquares.mp hp).1)
  exact hn.ne' hzero

end LegendreConjecture

/-- info: 'LegendreConjecture.spectral_relocateDyadic' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.spectral_relocateDyadic

/-- info: 'LegendreConjecture.spectral_vonMangoldt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.spectral_vonMangoldt

/-- info: 'LegendreConjecture.spectral_barrier' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.spectral_barrier

/-- info: 'LegendreConjecture.not_forall_prime_mass_of_spectrallyEquivalent' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.not_forall_prime_mass_of_spectrallyEquivalent
