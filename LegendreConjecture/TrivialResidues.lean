module

public import LegendreConjecture.TrivialZeroError
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The trivial-zero residues sum to the trivial contribution. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real Set

theorem trivial_residues {η : ℝ → ℝ} (hη : Continuous η) {n : ℕ} (hn : 4 ≤ n) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ∫ v in (-1 : ℝ)..1, η v * kernel (height n * v) t *
      exp ((-2 * ((k : ℝ) + 1) - 1/2) * (log (squareCenter n) + v)))
      (trivialContribution η n t) := by
  let u (v : ℝ) := log (squareCenter n) + v
  let q (v : ℝ) := exp (-2 * u v)
  let b (v : ℝ) := η v * kernel (height n * v) t * exp (-u v / 2) * q v
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hcenter : 3 < squareCenter n := by
    unfold squareCenter
    linarith only [hnR, sq_nonneg (n : ℝ)]
  have hlog : 1 < log (squareCenter n) :=
    (lt_log_iff_exp_lt (by linarith only [hcenter])).2 (exp_one_lt_three.trans hcenter)
  have hq_nonneg (v : ℝ) : 0 ≤ q v := (exp_pos _).le
  have hq : q (-1) < 1 := exp_lt_one_iff.mpr (by dsimp [u]; linarith only [hlog])
  have hu (v : ℝ) (hv : v ∈ uIoc (-1 : ℝ) 1) : -1 ≤ v := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    exact hv.1.le
  have hq_le (v : ℝ) (hv : v ∈ uIoc (-1 : ℝ) 1) : q v ≤ q (-1) := by
    apply exp_le_exp.mpr
    dsimp [u]
    linarith only [hu v hv]
  have hu_cont : Continuous u := continuous_const.add continuous_id
  have hq_cont : Continuous q := continuous_exp.comp (hu_cont.const_mul _)
  have hk_cont : Continuous (fun v : ℝ ↦ kernel (height n * v) t) :=
    continuous_const.mul (continuous_sinc.comp ((continuous_id.const_mul _).const_mul _))
  have hb_cont : Continuous b :=
    ((hη.mul hk_cont).mul (continuous_exp.comp (hu_cont.neg.div_const _))).mul hq_cont
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := (-1 : ℝ)) (b := 1)).bddAbove_image
    hb_cont.norm.continuousOn
  have hterm (k : ℕ) (v : ℝ) :
      η v * kernel (height n * v) t * exp ((-2 * ((k : ℝ) + 1) - 1/2) * u v) =
        b v * q v ^ k := by
    rw [show (-2 * ((k : ℝ) + 1) - 1/2) * u v =
        -u v / 2 + -2 * u v + (k : ℝ) * (-2 * u v) by ring,
      exp_add, exp_add, exp_nat_mul]
    simp only [b, q, mul_assoc]
  unfold trivialContribution
  change HasSum (fun k : ℕ ↦ ∫ v in (-1 : ℝ)..1, η v * kernel (height n * v) t *
    exp ((-2 * ((k : ℝ) + 1) - 1/2) * u v)) _
  simp_rw [hterm]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k (_ : ℝ) ↦ M * q (-1) ^ k) (fun k ↦ (hb_cont.mul (hq_cont.pow k)).aestronglyMeasurable)
    ?_ ?_ intervalIntegrable_const ?_
  · intro k
    refine ae_of_all _ fun v hv ↦ ?_
    have hvM : ‖b v‖ ≤ M := hM ⟨v, uIoc_subset_uIcc hv, rfl⟩
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (hq_nonneg v) k)]
    exact mul_le_mul hvM (pow_le_pow_left₀ (hq_nonneg v) (hq_le v hv) k)
      (pow_nonneg (hq_nonneg v) k) ((norm_nonneg _).trans hvM)
  · exact ae_of_all _ fun _ _ ↦
      ((hasSum_geometric_of_lt_one (hq_nonneg (-1)) hq).mul_left M).summable
  · refine ae_of_all _ fun v hv ↦ ?_
    let e := exp (2 * u v)
    have he : e ≠ 0 := (exp_pos _).ne'
    have hq_inv : q v = e⁻¹ := by
      change exp (-2 * u v) = (exp (2 * u v))⁻¹
      rw [← exp_neg, show -2 * u v = -(2 * u v) by ring]
    have hfactor : q v * (1 - q v)⁻¹ = (e - 1)⁻¹ := by
      rw [hq_inv, show 1 - e⁻¹ = (e - 1) / e by rw [sub_div, div_self he, one_div],
        inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ he, one_mul]
    have heval : b v * (1 - q v)⁻¹ =
        η v * kernel (height n * v) t * (exp (-u v / 2) / (e - 1)) := by
      dsimp only [b]
      rw [mul_assoc _ (q v), hfactor, mul_assoc, ← div_eq_mul_inv]
    change HasSum (fun k : ℕ ↦ b v * q v ^ k)
      (η v * kernel (height n * v) t * (exp (-u v / 2) / (e - 1)))
    rw [← heval]
    exact (hasSum_geometric_of_lt_one (hq_nonneg v) ((hq_le v hv).trans_lt hq)).mul_left (b v)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.trivial_residues' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.trivial_residues
