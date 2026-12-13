module

public import LegendreConjecture.ZetaUnitCount
import all LegendreConjecture.ShellEnergy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An inverse-cube tail bound for the positive zeta zeros. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset

/-- The inverse-cube weighted mass of any finite set of positive zeta zeros,
counted with analytic multiplicity, grows at most logarithmically with its center. -/
theorem zeta_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 0 ≤ V → ∀ S : Finset ℂ,
      (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.im) →
      (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / (1 + |z.im - V|)^3) ≤
        C * Real.log (V + 10) := by
  classical
  obtain ⟨C₀, hC₀, hcount⟩ := zeta_unit_count
  refine ⟨12 * C₀, by linarith, ?_⟩
  intro V hV S hS
  let m (z : ℂ) := (analyticOrderNatAt riemannZeta z : ℝ)
  let w (z : ℂ) := 1 + |z.im - V|
  let L := Real.log (V + 10)
  have hw (z : ℂ) : 1 ≤ w z := le_add_of_nonneg_right (abs_nonneg _)
  have hwpos (z : ℂ) : 0 < w z := zero_lt_one.trans_le (hw z)
  have hm (z : ℂ) : 0 ≤ m z := Nat.cast_nonneg _
  have ha : 0 < V + 10 := by linarith
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le ha]
    linarith [Real.exp_one_lt_three]
  have hbin (x : ℝ) : (∑ z ∈ S with x ≤ z.im ∧ z.im ≤ x + 1, m z / w z) ≤ 2 * C₀ * L := by
    let T := S.filter (fun z ↦ x ≤ z.im ∧ z.im ≤ x + 1)
    have hx : 0 < Real.log (|x| + 10) := Real.log_pos (by linarith [abs_nonneg x])
    have hT (z : ℂ) (hz : z ∈ T) : |z.im - x| ≤ 1 := by
      obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hz
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
    have hmass : (∑ z ∈ T, m z) ≤ C₀ * Real.log (|x| + 10) := by
      apply hcount x T
      intro z hz
      obtain ⟨hzero, him⟩ := hS z (mem_filter.mp hz).1
      exact ⟨hzero, him, hT z hz⟩
    change (∑ z ∈ T, m z / w z) ≤ _
    calc
      _ ≤ ∑ z ∈ T, (2 * L / Real.log (|x| + 10)) * m z := by
        apply sum_le_sum
        intro z hz
        have hdist : |x| ≤ V + w z := by
          calc
            |x| ≤ |x - z.im| + |z.im - V| + |V| := by
              simpa only [sub_add_sub_cancel, sub_add_cancel] using
                (abs_add_le (x - z.im + (z.im - V)) V).trans
                  (add_le_add (abs_add_le (x - z.im) (z.im - V)) le_rfl)
            _ ≤ V + w z := by
              rw [abs_sub_comm x z.im, abs_of_nonneg hV]
              dsimp [w]
              linarith [hT z hz]
        have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < |x| + 10) ha)
        rw [Real.log_div (by positivity) ha.ne'] at hlog
        have hratio : (|x| + 10) / (V + 10) ≤ 1 + w z := by
          apply (div_le_iff₀ ha).2
          nlinarith [mul_nonneg hV (hwpos z).le, hw z]
        have hscale : L + w z ≤ 2 * L * w z := by
          nlinarith only [hL, hw z, mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr (hw z))]
        have hweight : Real.log (|x| + 10) ≤ 2 * L * w z := by
          apply le_trans _ hscale
          change Real.log (|x| + 10) - L ≤ (|x| + 10) / (V + 10) - 1 at hlog
          linarith
        rw [div_mul_eq_mul_div]
        apply (div_le_div_iff₀ (hwpos z) hx).2
        calc
          m z * Real.log (|x| + 10) ≤ m z * (2 * L * w z) :=
            mul_le_mul_of_nonneg_left hweight (hm z)
          _ = _ := by ring
      _ = (2 * L / Real.log (|x| + 10)) * ∑ z ∈ T, m z := by rw [mul_sum]
      _ ≤ (2 * L / Real.log (|x| + 10)) * (C₀ * Real.log (|x| + 10)) :=
        mul_le_mul_of_nonneg_left hmass (div_nonneg (by linarith) hx.le)
      _ = 2 * C₀ * L := by
        rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hx.ne']
        ring
  have hK (z : ℂ) (_ : z ∈ S) :
      1 / w z ^ 2 ≤ if ⌊1 * |z.im - V|⌋₊ = 0 then 1 else 1 / (⌊1 * |z.im - V|⌋₊ : ℝ)^2 := by
    simp only [one_mul]
    split
    · exact (div_le_one (by positivity)).2 (one_le_pow₀ (hw z))
    · rename_i hk
      have hkpos : (0 : ℝ) < (⌊|z.im - V|⌋₊ : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hk
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      apply pow_le_pow_left₀ hkpos.le
      exact (Nat.floor_le (abs_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)
  change (∑ z ∈ S, m z / w z ^ 3) ≤ 12 * C₀ * L
  calc
    _ = ∑ z ∈ S, m z / w z * (1 / w z ^ 2) := by
      apply sum_congr rfl
      intro z _
      rw [div_mul_div_comm, mul_one, ← pow_succ']
    _ ≤ 2 * (2 * C₀ * L) * (1 + 2 * 1) :=
      weighted_sum_le_of_bins S (fun z ↦ m z / w z) Complex.im (fun z ↦ 1 / w z ^ 2)
        (fun z _ ↦ div_nonneg (hm z) (hwpos z).le) zero_lt_one
        (by positivity) (by simpa only [div_one] using hbin) V zero_le_one zero_le_one hK
    _ = 12 * C₀ * L := by ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeta_tail_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeta_tail_bound
