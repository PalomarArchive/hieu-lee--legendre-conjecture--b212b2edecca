module

public import LegendreConjecture.LocalPrimeScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact local prime criterion for the one-sided inverse-log-cube bound. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real Finset

/-- At each fixed scale, truncating improves the signed balance by a positive
amount of order log⁻³ n. The upper constant tends to zero as the scale grows. -/
theorem local_score_gap (rh : RiemannHypothesis) {D : ℝ} (hd : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let e := (2 * log n / n) * localPrimeScore n (D * log n) - (1 - 2 * cutoffAverage n)
      c / (log n)^3 ≤ e ∧ e ≤ (102400002 / D^3) / (log n)^3 := by
  obtain ⟨η,hη⟩ := exists_smoothBump
  obtain ⟨c,hc,hgap⟩ := local_signal_gap rh hη hd
  have hd0 : 0 < D := by linarith
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hgap,local_prime_score_error hη hd (show 0 < c/2 by positivity),
    local_prime_score_error hη hd (show 0 < 1/D^3 by positivity)] with n h hl hu
  dsimp only at h ⊢
  constructor
  · linarith only [h.1,(abs_le.mp hl).2,
      show c / (log n)^3 = 2 * (c/2 / (log n)^3) by ring]
  · linarith only [h.2,(abs_le.mp hu).1,
      show (102400002 / D^3) / (log n)^3 = (102400001 / D^3) / (log n)^3 +
        (1 / D^3) / (log n)^3 by ring]

theorem exists_score_scale {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ 102400002 / D^3 ≤ ε := by
  let D := 1 + 102400002 / ε
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hd0 : 0 < D := by linarith
  have ha : 102400002 / D^3 ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hd3 : D ≤ D^3 := le_self_pow₀ hd (by decide)
    have hD : 102400002 ≤ ε * D := by unfold D; field_simp; linarith
    exact hD.trans (mul_le_mul_of_nonneg_left hd3 he.le)
  exact ⟨D,hd,ha⟩

/-- Positivity at a single scale per requested tolerance suffices. -/
theorem overshoot_iff_local_score (rh : RiemannHypothesis) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, cutoffAverage n ≤ 1 / 2 + ε / (log n)^3) ↔
    ∀ D : ℝ, 1 ≤ D → ∀ᶠ n : ℕ in atTop, 0 < localPrimeScore n (D * log n) := by
  constructor
  · intro h D hd
    obtain ⟨c,hc,hg⟩ := local_score_gap rh hd
    filter_upwards [hg,h (c/4) (by positivity),eventual_log_window hd] with n hn hu hs
    have hl : 0 < log n := by linarith [hs.1]
    have hn0 : 0 < (n : ℝ) := by linarith [hs.2.1,hs.2.2]
    apply pos_of_mul_pos_right _ (show 0 ≤ 2 * log n / n by positivity)
    dsimp only at hn
    linarith only [hn.1,hu,show c/4 / (log n)^3 = c / (log n)^3 / 4 by ring,
      show 0 < c / (log n)^3 by positivity]
  · intro h ε he
    obtain ⟨D,hd,ha⟩ := exists_score_scale he
    obtain ⟨c,_,hg⟩ := local_score_gap rh hd
    filter_upwards [hg,h D hd,eventual_log_window hd] with n hn hp hs
    have hl : 0 < log n := by linarith [hs.1]
    have hpos : 0 ≤ 2 * log n / n * localPrimeScore n (D * log n) := by positivity
    dsimp only at hn
    have hb := hn.2.trans (div_le_div_of_nonneg_right ha (pow_nonneg hl.le 3))
    linarith only [hb,hpos,show 0 < ε / (log n)^3 by positivity]

/-- The logarithmic window can be tested using a single elementary expression at
each prime. Half-integer centering excludes all three removable singularities. -/
theorem local_prime_score_formula {n : ℕ} (hn : 1 ≤ n) (H : ℝ) :
    2 * π ^ 2 * localPrimeScore n H =
      ∑ p ∈ (localTerms n H).filter Nat.Prime,
        (1 - cos (2 * π * linearOffset n p)) /
          (linearOffset n p ^ 2 * (1 - linearOffset n p ^ 2)) := by
  rw [localPrimeScore,mul_sum]
  apply sum_congr rfl
  intro p _
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hne (k : ℤ) : linearOffset n p ≠ k := by
    intro he
    rw [linearOffset,div_eq_iff hn0.ne',squareCenter] at he
    have hz : 2 * (p : ℝ) = 2 * ((n : ℝ)^2 + n + (k : ℝ) * n) + 1 := by linarith
    have hz' : 2 * (p : ℤ) = 2 * ((n : ℤ)^2 + n + k * n) + 1 := by exact_mod_cast hz
    omega
  have hu : linearOffset n p ≠ 0 := by simpa using hne 0
  have hs : linearOffset n p ^ 2 ≠ 1 := by
    intro he
    rcases sq_eq_one_iff.mp he with h|h
    · exact hne 1 (by simpa using h)
    · exact hne (-1) (by simpa using h)
  have hk : fullKernel (linearOffset n p) = _ := integral_oneSidedKernel_eq_of_ne hu hs
  rw [hk, mul_assoc (2 * π^2)]
  field_simp

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.local_score_gap' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.local_score_gap

/-- info: 'LegendreConjecture.OneSidedZeros.overshoot_iff_local_score' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.overshoot_iff_local_score

/-- info: 'LegendreConjecture.OneSidedZeros.local_prime_score_formula' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.local_prime_score_formula
