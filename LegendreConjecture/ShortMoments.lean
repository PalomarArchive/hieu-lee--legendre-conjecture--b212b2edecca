module

public import LegendreConjecture.WeightDeletion
public import LegendreConjecture.Frontier.SquarePsi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-interval moments and primes between squares

An empty square interval forces a deficit at each of a consecutive run of centers.
A small moment rules out this run. The Gaussian scale is small enough for block
moments of order greater than two and for moments on sufficiently short local windows.
-/

@[expose] public section

namespace LegendreConjecture

open Filter Finset Asymptotics
open scoped Asymptotics Topology

/-- Windows in an empty square interval receive only proper prime power weight. -/
theorem shortDev_vonMangoldt_le_of_empty {n x H : ℕ} (hempty : primesBetweenSquares n = ∅)
    (hx : n ^ 2 ≤ x) (hx' : x ≤ n ^ 2 + n) (hH : H ≤ n) :
    shortDev ArithmeticFunction.vonMangoldt x H ≤ squarePrimePowerBudget n - H := by
  classical
  have hnp : ∀ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n), ¬ m.Prime := by
    intro m hm hp
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hm
    have hmem := mem_primesBetweenSquares.mpr ⟨⟨hl, by nlinarith only [hu]⟩, hp⟩
    simp [hempty] at hmem
  have hsum := sum_vonMangoldt_nonprime_between_squares_le n
  rw [filter_eq_self.mpr hnp] at hsum
  have hmono : shortDev ArithmeticFunction.vonMangoldt x H ≤
      shortDev ArithmeticFunction.vonMangoldt (n ^ 2) (2 * n) + (2 * n : ℕ) - H := by
    simp only [shortDev_vonMangoldt]
    have hlow := Chebyshev.psi_mono (show (↑(n ^ 2 : ℕ) : ℝ) ≤ x by exact_mod_cast hx)
    have hup := Chebyshev.psi_mono
      (show (↑(x + H : ℕ) : ℝ) ≤ ↑(n ^ 2 + 2 * n : ℕ) by
        exact_mod_cast (show x + H ≤ n ^ 2 + 2 * n by omega))
    linarith only [hlow, hup]
  apply hmono.trans
  unfold shortDev
  change _ ≤ (∑ r ∈ (Nat.log 2 (n ^ 2 + 2 * n)).primesLE.erase 2,
    Real.log (n ^ 2 + 2 * n : ℕ) / r) - H
  linarith only [hsum]

/-- The sum of absolute deviations to order `q` over `L` consecutive centers. -/
noncomputable def windowMoment (a : ℕ → ℝ) (q : ℝ) (H y L : ℕ) : ℝ :=
  ∑ x ∈ Ico y (y + L), |shortDev a x H| ^ q

/-- The moment over centers `X ≤ x < 3 * X` at the integer square-root scale. -/
noncomputable def blockMoment (a : ℕ → ℝ) (q : ℝ) (X : ℕ) : ℝ :=
  windowMoment a q (Nat.sqrt X) X (2 * X)

/-- An empty square interval contributes at least `n + 1` large deviations. -/
theorem eventually_windowMoment_ge_of_empty {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, primesBetweenSquares n = ∅ → ∀ L : ℕ, n + 1 ≤ L →
      ((n : ℝ) + 1) * ((n : ℝ) / 2) ^ q ≤
        windowMoment ArithmeticFunction.vonMangoldt q n (n ^ 2) L := by
  filter_upwards [squarePrimePowerBudget_isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hb hempty L hL
  have hb' : squarePrimePowerBudget n ≤ (n : ℝ) / 2 := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_eq_abs] at hb
    linarith only [le_abs_self (squarePrimePowerBudget n), hb]
  let s := Ico (n ^ 2) (n ^ 2 + (n + 1))
  calc
    _ = ∑ _x ∈ s, ((n : ℝ) / 2) ^ q := by
      simp [s, Nat.card_Ico]
    _ ≤ ∑ x ∈ s, |shortDev ArithmeticFunction.vonMangoldt x n| ^ q := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hx
      have hd := shortDev_vonMangoldt_le_of_empty hempty hlo (by omega) le_rfl
      apply Real.rpow_le_rpow (by positivity) _ hq.le
      linarith only [hd, hb', neg_le_abs (shortDev ArithmeticFunction.vonMangoldt x n)]
    _ ≤ windowMoment ArithmeticFunction.vonMangoldt q n (n ^ 2) L := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨hl, hu⟩ := mem_Ico.mp hx
        exact mem_Ico.mpr ⟨hl, by omega⟩
      · intro x _ _
        positivity

private theorem exists_prime_of_not_empty {n : ℕ} (h : primesBetweenSquares n ≠ ∅) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime := by
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
  exact ⟨p, mem_primesBetweenSquares.mp hp⟩

/-- A moment below the empty-interval threshold forces a prime in every large square interval. -/
theorem eventuallyLegendre_of_windowMoment {q : ℝ} (hq : 0 < q)
    (h : ∀ᶠ n : ℕ in atTop, windowMoment ArithmeticFunction.vonMangoldt q n (n ^ 2) (n + 1) <
      ((n : ℝ) + 1) * ((n : ℝ) / 2) ^ q) : EventuallyLegendre := by
  filter_upwards [h, eventually_windowMoment_ge_of_empty hq] with n hw hl
  exact exists_prime_of_not_empty fun he ↦ hw.not_ge (hl he _ le_rfl)

private theorem tendsto_nat_square : Tendsto (fun n : ℕ ↦ n ^ 2) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.le_self_pow (by decide : 2 ≠ 0) n) tendsto_id

private theorem square_rpow (n : ℕ) (q : ℝ) :
    ((n ^ 2 : ℕ) : ℝ) ^ ((q + 1) / 2) = (n : ℝ) ^ (q + 1) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  push_cast
  ring


private theorem moment_threshold_le {n : ℕ} (hn : 0 < n) (q : ℝ) :
    (1 / 2 : ℝ) ^ q * ((n ^ 2 : ℕ) : ℝ) ^ ((q + 1) / 2) ≤
      ((n : ℝ) + 1) * ((n : ℝ) / 2) ^ q := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : ((n : ℝ) / 2) ^ q = (n : ℝ) ^ q * (1 / 2 : ℝ) ^ q := by
    rw [show (n : ℝ) / 2 = (n : ℝ) * (1 / 2) by ring,
      Real.mul_rpow hnR.le (by norm_num)]
  rw [square_rpow, Real.rpow_add_one hnR.ne', he]
  calc
    _ = (n : ℝ) * ((n : ℝ) ^ q * (1 / 2 : ℝ) ^ q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- A block moment below the persistence scale forces eventual Legendre. -/
theorem eventuallyLegendre_of_blockMoment_isLittleO {q : ℝ} (hq : 0 < q)
    (h : (fun X : ℕ ↦ blockMoment ArithmeticFunction.vonMangoldt q X) =o[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ ((q + 1) / 2)) : EventuallyLegendre := by
  let c : ℝ := (1 / 2 : ℝ) ^ q
  have hc : 0 < c := by dsimp [c]; positivity
  have hs := tendsto_nat_square.eventually (h.def (half_pos hc))
  filter_upwards [hs, eventually_windowMoment_ge_of_empty hq, eventually_gt_atTop 0]
    with n hn he hn0
  apply exists_prime_of_not_empty
  intro hempty
  have hL : n + 1 ≤ 2 * n ^ 2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) n
    omega
  have hlo := he hempty (2 * n ^ 2) hL
  change ‖blockMoment ArithmeticFunction.vonMangoldt q (n ^ 2)‖ ≤
    c / 2 * ‖((n ^ 2 : ℕ) : ℝ) ^ ((q + 1) / 2)‖ at hn
  rw [blockMoment, Nat.sqrt_eq', Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_eq_abs] at hn
  have hpos : 0 < ((n ^ 2 : ℕ) : ℝ) ^ ((q + 1) / 2) := by positivity
  have hlt := mul_lt_mul_of_pos_right (show c / 2 < c by linarith only [hc]) hpos
  exact hlt.not_ge ((moment_threshold_le hn0 q).trans (hlo.trans
    ((le_abs_self _).trans hn)))

/-- The Gaussian prediction for the block moment of order `q`. -/
noncomputable def gaussianScale (q : ℝ) (X : ℕ) : ℝ :=
  (X : ℝ) ^ (1 + q / 4) * Real.log X ^ (q / 2)

/-- Above order two, the Gaussian scale is smaller than the persistence scale. -/
theorem gaussianScale_isLittleO {q : ℝ} (hq : 2 < q) :
    gaussianScale q =o[atTop] fun X : ℕ ↦ (X : ℝ) ^ ((q + 1) / 2) := by
  have hl := (isLittleO_log_rpow_rpow_atTop (q / 2)
    (show 0 < (q + 1) / 2 - (1 + q / 4) by linarith only [hq])).comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ ↦ (X : ℝ)) atTop atTop)
  refine (hl.mul_isBigO (isBigO_refl (fun X : ℕ ↦ (X : ℝ) ^ (1 + q / 4)) atTop)).congr'
    (Eventually.of_forall fun X ↦ mul_comm _ _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  change (X : ℝ) ^ ((q + 1) / 2 - (1 + q / 4)) * (X : ℝ) ^ (1 + q / 4) = _
  rw [← Real.rpow_add hXR, sub_add_cancel]

/-- At orders from zero to two, the Gaussian scale dominates the persistence scale. -/
theorem isLittleO_gaussianScale {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 2) :
    (fun X : ℕ ↦ (X : ℝ) ^ ((q + 1) / 2)) =o[atTop] gaussianScale q := by
  have hcast : Tendsto (fun X : ℕ ↦ (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases hq.eq_or_lt with rfl | hq
  · have h0 (X : ℕ) : gaussianScale 0 X = (X : ℝ) := by simp [gaussianScale]
    refine IsLittleO.congr_right (g₁ := fun X : ℕ ↦ (X : ℝ)) ?_ fun X ↦ (h0 X).symm
    simp only [zero_add]
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX hz
      exact ((Nat.cast_pos.mpr hX : (0 : ℝ) < X).ne' hz).elim
    · refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hcast).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
      have hXR : (0 : ℝ) < X := by exact_mod_cast hX
      change (X : ℝ) ^ (-(1 / 2 : ℝ)) = (X : ℝ) ^ (1 / 2 : ℝ) / X
      rw [← Real.rpow_sub_one hXR.ne', show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num]
  have hpow : (fun X : ℕ ↦ (X : ℝ) ^ ((q + 1) / 2)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (1 + q / 4) := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by linarith only [hq2])
  have hlog : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] fun X : ℕ ↦ Real.log X ^ (q / 2) := by
    apply (isLittleO_one_left_iff ℝ).mpr
    apply tendsto_atTop_mono (fun X : ℕ ↦ le_abs_self (Real.log X ^ (q / 2)))
    exact (tendsto_rpow_atTop (half_pos hq)).comp (Real.tendsto_log_atTop.comp hcast)
  exact (hpow.mul_isLittleO hlog).congr_left fun X ↦ mul_one _

/-- A super-quadratic block moment of Gaussian size forces eventual Legendre. -/
theorem eventuallyLegendre_of_blockMoment_isBigO_gaussianScale {q : ℝ} (hq : 2 < q)
    (h : (fun X : ℕ ↦ blockMoment ArithmeticFunction.vonMangoldt q X) =O[atTop]
      gaussianScale q) : EventuallyLegendre :=
  eventuallyLegendre_of_blockMoment_isLittleO (by linarith only [hq])
    (h.trans_isLittleO (gaussianScale_isLittleO hq))

/-- Gaussian-size moments on sufficiently short local windows force eventual Legendre. -/
theorem eventuallyLegendre_of_local_windowMoment {q K : ℝ} (hq : 0 < q) {L : ℕ → ℕ}
    (hL : ∀ᶠ X : ℕ in atTop, Nat.sqrt X + 1 ≤ L X)
    (hsmall : Tendsto (fun X : ℕ ↦ (L X : ℝ) * Real.log X ^ (q / 2) /
      (X : ℝ) ^ (q / 4 + 1 / 2)) atTop (nhds 0))
    (h : ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, X ≤ y → y ≤ 3 * X →
      windowMoment ArithmeticFunction.vonMangoldt q (Nat.sqrt X) y (L X) ≤
        K * L X * (Real.sqrt X * Real.log X) ^ (q / 2)) : EventuallyLegendre := by
  let c : ℝ := (1 / 2 : ℝ) ^ q
  have hc : 0 < c := by dsimp [c]; positivity
  have hratio : Tendsto (fun X : ℕ ↦ K * L X * (Real.sqrt X * Real.log X) ^ (q / 2) /
      (X : ℝ) ^ ((q + 1) / 2)) atTop (nhds 0) := by
    refine (show Tendsto (fun X : ℕ ↦ K * ((L X : ℝ) * Real.log X ^ (q / 2) /
        (X : ℝ) ^ (q / 4 + 1 / 2))) atTop (nhds 0) by
      simpa only [mul_zero] using tendsto_const_nhds.mul hsmall).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    have hXR : (0 : ℝ) < X := by exact_mod_cast hX
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hXR.le,
      show 1 / (2 : ℝ) * (q / 2) = q / 4 by ring,
      show (q + 1) / 2 = q / 4 + (q / 4 + 1 / 2) by ring,
      Real.rpow_add hXR (q / 4) (q / 4 + 1 / 2)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hXR (q / 4)),
      ne_of_gt (Real.rpow_pos_of_pos hXR (q / 4 + 1 / 2))]
  filter_upwards [tendsto_nat_square.eventually hL, tendsto_nat_square.eventually h,
    tendsto_nat_square.eventually (hratio.eventually (gt_mem_nhds hc)),
    eventually_windowMoment_ge_of_empty hq, eventually_gt_atTop (0 : ℕ)]
    with n hnL hn hnratio hlo hn0
  apply exists_prime_of_not_empty
  intro he
  change (n ^ 2).sqrt + 1 ≤ L (n ^ 2) at hnL
  rw [Nat.sqrt_eq'] at hnL
  have hu := hn (n ^ 2) le_rfl (by omega)
  rw [Nat.sqrt_eq'] at hu
  have hpos : 0 < ((n ^ 2 : ℕ) : ℝ) ^ ((q + 1) / 2) := by positivity
  have hlt : K * L (n ^ 2) * (Real.sqrt (n ^ 2 : ℕ) * Real.log (n ^ 2 : ℕ)) ^ (q / 2) <
      c * ((n ^ 2 : ℕ) : ℝ) ^ ((q + 1) / 2) := (div_lt_iff₀ hpos).mp hnratio
  exact hlt.not_ge ((moment_threshold_le hn0 q).trans
    ((hlo he (L (n ^ 2)) hnL).trans hu))

end LegendreConjecture

/-- info: 'LegendreConjecture.shortDev_vonMangoldt_le_of_empty' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.shortDev_vonMangoldt_le_of_empty

/-- info: 'LegendreConjecture.eventually_windowMoment_ge_of_empty' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.eventually_windowMoment_ge_of_empty

/-- info: 'LegendreConjecture.eventuallyLegendre_of_windowMoment' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.eventuallyLegendre_of_windowMoment

/-- info: 'LegendreConjecture.eventuallyLegendre_of_blockMoment_isLittleO' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.eventuallyLegendre_of_blockMoment_isLittleO

/-- info: 'LegendreConjecture.gaussianScale_isLittleO' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.gaussianScale_isLittleO

/-- info: 'LegendreConjecture.isLittleO_gaussianScale' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.isLittleO_gaussianScale

/-- info: 'LegendreConjecture.eventuallyLegendre_of_blockMoment_isBigO_gaussianScale'
    depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.eventuallyLegendre_of_blockMoment_isBigO_gaussianScale

/-- info: 'LegendreConjecture.eventuallyLegendre_of_local_windowMoment' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.eventuallyLegendre_of_local_windowMoment
