module

public import LegendreConjecture.CurvatureLimit
public import LegendreConjecture.SquareExplicitFormula
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer the curvature bound to a uniform gap below one half. -/

public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Filter Real Finset
open scoped Topology

/-- A subcritical normalized bend at any admissible width forces a uniform gap. -/
theorem eventually_cutoffAverage_gap_of_bend {c : ℝ} (hc : c < 1 / (4 * gridConstant)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 < a →
      (log (height n)) ^ 4 ≤ a * height n →
      squareBend n a / (4 * a * height n) ≤ c → |cutoffAverage n| ≤ 1 / 2 - δ := by
  by_cases hcneg : c < 0
  · refine ⟨1 / 4, by positivity, Eventually.of_forall fun n a ha _ hb ↦ ?_⟩
    have hb0 : 0 ≤ squareBend n a / (4 * a * height n) :=
      div_nonneg (squareBend_nonneg n ha) (by unfold height; positivity)
    exact (hcneg.not_ge (hb0.trans hb)).elim
  have hg : 0 < gridConstant := by unfold gridConstant; positivity
  have hprod := (lt_div_iff₀ (mul_pos (by positivity) hg)).mp hc
  have hs : sqrt (gridConstant * c) < 1 / 2 := by
    rw [sqrt_lt' (by positivity)]
    nlinarith only [hprod]
  have hcont : Continuous (fun ε : ℝ ↦ sqrt ((gridConstant + ε) * c) + ε) := by
    fun_prop
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), sqrt ((gridConstant + ε) * c) + ε < 1 / 2 :=
    (hcont.continuousAt.eventually (gt_mem_nhds (by simpa only [add_zero] using hs)))
      |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hεpos⟩ := (hnear.and self_mem_nhdsWithin).exists
  change 0 < ε at hεpos
  refine ⟨1 / 2 - (sqrt ((gridConstant + ε) * c) + ε), sub_pos.mpr hε, ?_⟩
  filter_upwards [eventually_cutoffAverage_le_bend hεpos] with n hn a ha hwidth hb
  have hle := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb (add_nonneg hg.le hεpos.le))
  rw [sub_sub_cancel]
  exact (hn a ha hwidth).trans (add_le_add hle le_rfl)

/-- Under RH, every admissible width at a sufficiently large empty interval has
normalized bend above each fixed subcritical value. -/
theorem eventually_bend_of_empty (rh : RiemannHypothesis) {c : ℝ}
    (hc : c < 1 / (4 * gridConstant)) :
    ∀ᶠ n : ℕ in atTop, emptyInterval n → ∀ a : ℝ, 0 < a →
      (log (height n)) ^ 4 ≤ a * height n → c < squareBend n a / (4 * a * height n) := by
  obtain ⟨δ, hδ, hgap⟩ := eventually_cutoffAverage_gap_of_bend hc
  filter_upwards [hgap, prime_mass_of_rh rh hδ] with n hn hm he a ha hwidth
  apply lt_of_not_ge
  intro hb
  have hq := (le_abs_self _).trans (hn a ha hwidth hb)
  rw [he.primes_eq_empty, card_empty, Nat.cast_zero, zero_mul, zero_mul] at hm
  exact (mul_nonneg (by linarith only [hq, hδ]) (Nat.cast_nonneg n)).not_gt hm

/-- Under RH, a single admissible width with subcritical normalized bend suffices
at each sufficiently large anchor whose signed average is at least one quarter. -/
theorem eventually_legendre_of_bend (rh : RiemannHypothesis) {c : ℝ}
    (hc : c < 1 / (4 * gridConstant))
    (hb : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n → ∃ a : ℝ, 0 < a ∧
      (log (height n)) ^ 4 ≤ a * height n ∧ squareBend n a / (4 * a * height n) ≤ c) :
    EventuallyLegendre := by
  obtain ⟨δ, hδ, hgap⟩ := eventually_cutoffAverage_gap_of_bend hc
  apply eventually_legendre_of_rh_average rh (lt_min hδ (by positivity : (0 : ℝ) < 1 / 4))
  filter_upwards [hgap, hb] with n hg hn
  by_cases hq : 1 / 4 ≤ cutoffAverage n
  · obtain ⟨a, ha, hwidth, hle⟩ := hn hq
    have hbound := (le_abs_self _).trans (hg a ha hwidth hle)
    linarith only [hbound, min_le_left δ (1 / 4 : ℝ)]
  · linarith only [lt_of_not_ge hq, min_le_right δ (1 / 4 : ℝ)]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_cutoffAverage_gap_of_bend' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_cutoffAverage_gap_of_bend

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_bend_of_empty' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_bend_of_empty

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_bend' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_bend
