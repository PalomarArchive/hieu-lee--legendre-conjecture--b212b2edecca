module

public import LegendreConjecture.MovingWindowCriterion
import all LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.Linarith

/-! Transfer the positive zero-signal deficit to the residual and prime-signal energies. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory intervalIntegral

/-- The squared positive part of the zero-signal deficit on the window. -/
@[expose] noncomputable def deficitEnergy (n : ℕ) (a L : ℝ) : ℝ :=
  ∫ t in a..a + L, (max 0 (1 - 2 * zeroSignalThrough n (a + L) t)) ^ 2

/-- The squared positive part of the residual on the window. -/
@[expose] noncomputable def residualEnergy (η : ℝ → ℝ) (n : ℕ) (a L : ℝ) : ℝ :=
  ∫ t in a..a + L, (max 0 (1 - primeSignal η n t - 2 * zeroSignalThrough n (a + L) t)) ^ 2

theorem deficitEnergy_le (η : ℝ → ℝ) (n : ℕ) (a L : ℝ) (hL : 0 ≤ L) :
    deficitEnergy n a L ≤ 2 * residualEnergy η n a L +
      2 * (∫ t in a..a + L, primeSignal η n t ^ 2) := by
  have hab : a ≤ a + L := le_add_of_nonneg_right hL
  let μ := volume.restrict (Set.Ioc a (a + L))
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hzero : MemLp (zeroSignalThrough n (a + L)) 2 μ := by
    unfold zeroSignalThrough
    apply memLp_finsetSum
    intro z _
    exact (memLp_const _).indicator (by
      solve_by_elim only [measurable_cutoff n z,
        (measurable_cutoff n z).nullMeasurableSet (μ := μ)])
  have hprimeSq : IntervalIntegrable (fun t ↦ primeSignal η n t ^ 2) volume a (a + L) :=
    ((continuous_primeSignal η n).pow 2).intervalIntegrable _ _
  have hprime : MemLp (primeSignal η n) 2 μ :=
    (memLp_two_iff_integrable_sq (continuous_primeSignal η n).aestronglyMeasurable).2 hprimeSq.1
  have hone : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := memLp_const _
  have hdeficit : IntervalIntegrable
      (fun t ↦ (max 0 (1 - 2 * zeroSignalThrough n (a + L) t)) ^ 2) volume a (a + L) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    simpa only [IntegrableOn, μ, Pi.sub_apply, max_comm (0 : ℝ)] using
      (hone.sub (hzero.const_mul 2)).pos_part.integrable_sq
  have hresidual : IntervalIntegrable
      (fun t ↦ (max 0 (1 - primeSignal η n t - 2 * zeroSignalThrough n (a + L) t)) ^ 2)
      volume a (a + L) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    simpa only [IntegrableOn, μ, Pi.sub_apply, max_comm (0 : ℝ)] using
      ((hone.sub hprime).sub (hzero.const_mul 2)).pos_part.integrable_sq
  unfold deficitEnergy residualEnergy
  calc
    _ ≤ ∫ t in a..a + L,
          2 * (max 0 (1 - primeSignal η n t - 2 * zeroSignalThrough n (a + L) t)) ^ 2 +
          2 * primeSignal η n t ^ 2 := by
      apply integral_mono_on hab hdeficit ((hresidual.const_mul 2).add (hprimeSq.const_mul 2))
      intro t _
      let p := primeSignal η n t
      let z := 2 * zeroSignalThrough n (a + L) t
      let r := max 0 (1 - p - z)
      change (max 0 (1 - z)) ^ 2 ≤ 2 * r ^ 2 + 2 * p ^ 2
      have hmax : max 0 (1 - z) ≤ r + |p| := by
        apply max_le (add_nonneg (le_max_left _ _) (abs_nonneg _))
        linarith only [le_max_right 0 (1 - p - z), le_abs_self p]
      calc
        _ ≤ (r + |p|) ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hmax 2
        _ ≤ 2 * r ^ 2 + 2 * |p| ^ 2 := by nlinarith only [sq_nonneg (r - |p|)]
        _ = _ := by rw [sq_abs]
    _ = _ := by
      rw [integral_add (hresidual.const_mul 2) (hprimeSq.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.deficitEnergy_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.deficitEnergy_le
