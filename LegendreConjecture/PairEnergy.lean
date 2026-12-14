module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-space pair energy

The energy of the two smoothed coefficient sums expands into a pair sum of
kernel overlaps. Testing against a function that varies slowly near the
ordinates costs at most the kernel's first absolute moment times the weighted
variation bound.
-/

@[expose] public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory

/-- The squared energy of the two coefficient sums after smoothing by `K`. -/
noncomputable def pairEnergy (K : ℝ → ℝ) (S : Finset ℂ) (a b : ℂ → ℝ) : ℝ :=
  ∫ x : ℝ, ((∑ z ∈ S, a z * K (x - z.im)) ^ 2 + (∑ z ∈ S, b z * K (x - z.im)) ^ 2)

theorem pairEnergy_nonneg (K : ℝ → ℝ) (S : Finset ℂ) (a b : ℂ → ℝ) :
    0 ≤ pairEnergy K S a b :=
  integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem energyIntegrand_eq_pairSum
    (K : ℝ → ℝ) (S : Finset ℂ) (a b : ℂ → ℝ) (x : ℝ) :
    (∑ z ∈ S, a z * K (x - z.im)) ^ 2 + (∑ z ∈ S, b z * K (x - z.im)) ^ 2 =
      ∑ z ∈ S, ∑ w ∈ S,
        (a z * a w + b z * b w) * (K (x - z.im) * K (x - w.im)) := by
  rw [pow_two, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  ring

private theorem integrable_kernelOverlap {K : ℝ → ℝ} {C : ℝ}
    (hb : ∀ x, |K x| ≤ C) (hi : Integrable K) (u v : ℝ) :
    Integrable (fun x ↦ K (x - u) * K (x - v)) :=
  (hi.comp_sub_right u).mul_bdd (hi.comp_sub_right v).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb (x - v))

/-- Expanding the squares expresses the energy as a sum over ordered pairs. -/
theorem pairEnergy_eq_pairSum {K : ℝ → ℝ} {C : ℝ}
    (hb : ∀ x, |K x| ≤ C) (hi : Integrable K)
    (S : Finset ℂ) (a b : ℂ → ℝ) :
    pairEnergy K S a b =
      ∑ z ∈ S, ∑ w ∈ S,
        (a z * a w + b z * b w) * (∫ x : ℝ, K (x - z.im) * K (x - w.im)) := by
  have hpair (z w : ℂ) :
      Integrable (fun x ↦ (a z * a w + b z * b w) * (K (x - z.im) * K (x - w.im))) :=
    (integrable_kernelOverlap hb hi z.im w.im).const_mul _
  simp only [pairEnergy, energyIntegrand_eq_pairSum]
  rw [integral_finsetSum S (fun z _ ↦ integrable_finsetSum S (fun w _ ↦ hpair z w))]
  apply Finset.sum_congr rfl
  intro z _
  rw [integral_finsetSum S (fun w _ ↦ hpair z w)]
  simp only [integral_const_mul]

/-- Test the smoothed sums by a function with controlled variation from each
ordinate, using the first moment of the nonnegative unit-mass kernel. -/
theorem pairEnergy_test {K : ℝ → ℝ} {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hk : ∀ x, 0 ≤ K x) (hb : ∀ x, K x ≤ 1) (hi : Integrable K)
    (hm : (∫ x : ℝ, K x) = 1) (hi' : Integrable (fun x : ℝ ↦ |x| * K x))
    (hm' : (∫ x : ℝ, |x| * K x) ≤ 2 * M)
    (S : Finset ℂ) (a b : ℂ → ℝ) (g : ℝ → ℝ) (hg : Integrable (fun x ↦ g x ^ 2))
    (happrox : ∀ z ∈ S, ∀ x : ℝ, |g x - g z.im| ≤ L * |x - z.im|) :
    (∑ z ∈ S, a z * g z.im) ≤
      3 * pairEnergy K S a b + (∫ x : ℝ, g x ^ 2) / 12 + 2 * M * L * ∑ z ∈ S, |a z| := by
  let A (x : ℝ) := ∑ z ∈ S, a z * K (x - z.im)
  let B (x : ℝ) := ∑ z ∈ S, b z * K (x - z.im)
  let E (x : ℝ) := A x ^ 2 + B x ^ 2
  let F (x : ℝ) := ∑ z ∈ S, (a z * g z.im) * K (x - z.im)
  let R (x : ℝ) := ∑ z ∈ S, (|a z| * L) * (|x - z.im| * K (x - z.im))
  have hE : Integrable E := by
    have hkabs (x : ℝ) : |K x| ≤ 1 := by simpa only [abs_of_nonneg (hk x)] using hb x
    simp only [E, A, B, energyIntegrand_eq_pairSum]
    exact integrable_finsetSum S fun z _ ↦ integrable_finsetSum S fun w _ ↦
      (integrable_kernelOverlap hkabs hi z.im w.im).const_mul _
  have hFterm (z : ℂ) : Integrable (fun x ↦ (a z * g z.im) * K (x - z.im)) :=
    (hi.comp_sub_right z.im).const_mul _
  have hRterm (z : ℂ) :
      Integrable (fun x ↦ (|a z| * L) * (|x - z.im| * K (x - z.im))) :=
    (hi'.comp_sub_right z.im).const_mul _
  have hF : Integrable F := integrable_finsetSum S fun z _ ↦ hFterm z
  have hR : Integrable R := integrable_finsetSum S fun z _ ↦ hRterm z
  have hg' : Integrable (fun x ↦ g x ^ 2 / 12) := by
    simpa only [div_eq_mul_inv] using hg.mul_const (12⁻¹)
  have hpoint (x : ℝ) : F x ≤ 3 * E x + g x ^ 2 / 12 + R x := by
    have htest : F x ≤ A x * g x + R x := by
      simp only [F, A, R, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro z hz
      have hterm : a z * (g z.im - g x) ≤ |a z| * (L * |x - z.im|) := by
        calc
          _ ≤ |a z * (g z.im - g x)| := le_abs_self _
          _ = |a z| * |g x - g z.im| := by rw [abs_mul, abs_sub_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left (happrox z hz x) (abs_nonneg _)
      have hweighted := mul_le_mul_of_nonneg_right hterm (hk (x - z.im))
      linarith only [hweighted]
    have hyoung : A x * g x ≤ 3 * E x + g x ^ 2 / 12 := by
      dsimp only [E]
      nlinarith only [sq_nonneg (6 * A x - g x), sq_nonneg (B x)]
    exact htest.trans (add_le_add_left hyoung _)
  have hFint : (∫ x : ℝ, F x) = ∑ z ∈ S, a z * g z.im := by
    unfold F
    rw [integral_finsetSum S (fun z _ ↦ hFterm z)]
    simp only [integral_const_mul, integral_sub_right_eq_self, hm, mul_one]
  have hRint : (∫ x : ℝ, R x) ≤ 2 * M * L * ∑ z ∈ S, |a z| := by
    unfold R
    rw [integral_finsetSum S (fun z _ ↦ hRterm z), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun x : ℝ ↦ |x| * K x) z.im]
    calc
      _ = (∫ x : ℝ, |x| * K x) * (|a z| * L) := mul_comm _ _
      _ ≤ (2 * M) * (|a z| * L) :=
        mul_le_mul hm' le_rfl (mul_nonneg (abs_nonneg _) hL) (mul_nonneg zero_le_two hM)
      _ = _ := by ring
  have hbound := integral_mono hF (((hE.const_mul 3).add hg').add hR) hpoint
  rw [hFint, integral_add' ((hE.const_mul 3).add hg') hR,
    integral_add' (hE.const_mul 3) hg', integral_const_mul, integral_div] at hbound
  exact hbound.trans (add_le_add_right hRint _)

end LegendreConjecture.OneSidedZeros
