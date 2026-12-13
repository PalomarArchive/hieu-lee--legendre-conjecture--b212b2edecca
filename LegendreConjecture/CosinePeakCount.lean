module

public import LegendreConjecture.LogAnchorSpacing
import LegendreConjecture.CosineEnergy
import LegendreConjecture.PeakPacking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound on the number of large cosine sums at logarithmic square-center anchors. -/

public section

namespace LegendreConjecture.OneSidedZeros

/-- Unit-bin and total mass bounds limit the number of large samples in a dyadic block. -/
theorem cosine_peak_count {ι : Type*} (S : Finset ι) (b u : ι → ℝ) {N : ℕ}
    (hN : 1 ≤ N) {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hu : ∀ i ∈ S, |u i| ≤ 32 * N)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1, b i) ≤ B)
    (hmass : (∑ i ∈ S, b i) ≤ 33 * N * B) (A : Finset ℕ) (hA : A ⊆ Finset.Ico N (2 * N))
    (hbig : ∀ n ∈ A, δ * N / 2 ≤ |∑ i ∈ S, b i * Real.cos (Real.log (squareCenter n) * u i)|) :
    (A.card : ℝ) ≤ 1000000000 * (B / δ) ^ 3 := by
  let x (n : ℕ) := Real.log (squareCenter n)
  let F (t : ℝ) := ∑ i ∈ S, b i * Real.cos (t * u i)
  let r : ℝ := δ / (8192 * N * B)
  let h : ℝ := δ * N / 4
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith only [hN']
  have hBpos : 0 < B := by linarith only [hB]
  have hr : 0 < r := by dsimp [r]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hspacing : r ≤ 1 / (4 * (N : ℝ)) := calc
    r ≤ δ / (4 * (N : ℝ)) := by
      apply div_le_div_of_nonneg_left hd.le (by positivity)
      nlinarith only [hNpos, mul_le_mul_of_nonneg_left hB hNpos.le]
    _ ≤ 1 / (4 * (N : ℝ)) := div_le_div_of_nonneg_right hd1 (by positivity)
  have hr_one : r ≤ 1 := hspacing.trans <| (div_le_one (by positivity)).2 (by linarith only [hN'])
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hlarge (n : ℕ) (hn : n ∈ A) (t : ℝ) (ht : t ∈ Set.Ioc (x n) (x n + r)) :
      h ≤ |F t| := by
    obtain ⟨hlo, hhi⟩ := Set.mem_Ioc.mp ht
    have hdist : |x n - t| ≤ r := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo.le)]
      linarith only [hhi]
    have hchange : |F (x n) - F t| ≤ h := calc
      |F (x n) - F t| ≤ ∑ i ∈ S,
          |b i * Real.cos (x n * u i) - b i * Real.cos (t * u i)| := by
        unfold F
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, (32 * N * r) * b i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul, abs_of_nonneg (hb i hi)]
        calc
          _ ≤ b i * |x n * u i - t * u i| :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (hb i hi)
          _ = b i * (|x n - t| * |u i|) := by rw [← sub_mul, abs_mul]
          _ ≤ b i * (r * (32 * N)) := mul_le_mul_of_nonneg_left
            (mul_le_mul hdist (hu i hi) (abs_nonneg _) hr.le) (hb i hi)
          _ = (32 * N * r) * b i := by ring
      _ ≤ (32 * N * r) * (33 * N * B) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = (33 / 256) * (δ * N) := by
        dsimp [r]
        field_simp
        ring
      _ ≤ h := by
        dsimp [h]
        linarith only [mul_nonneg hd.le hNpos.le]
    have htriangle := abs_add_le (F t) (F (x n) - F t)
    rw [show F t + (F (x n) - F t) = F (x n) by ring] at htriangle
    have hanchor : δ * N / 2 ≤ |F (x n)| := hbig n hn
    dsimp [h] at hchange ⊢
    linarith only [hanchor, htriangle, hchange]
  have hpack := peak_packing A x F hr hh hc
    (a := x N)
    (fun n hn ↦ by
      have hloc := log_anchor_location hN (hA hn)
      exact ⟨hloc.1, (add_le_add le_rfl hr_one).trans hloc.2⟩)
    (fun n hn m hm hne ↦ hspacing.trans (log_anchor_spacing hN (hA hn) (hA hm) hne))
    hlarge
  apply le_of_mul_le_mul_right _ (show 0 < r * h ^ 2 by positivity)
  calc
    (A.card : ℝ) * (r * h ^ 2) = (A.card : ℝ) * r * h ^ 2 := (mul_assoc _ _ _).symm
    _ ≤ ∫ t in x N..x N + 4, F t ^ 2 := hpack
    _ ≤ 160 * B * ∑ i ∈ S, b i := cosine_energy_of_unit_bins S b u hb hBpos.le hbin (x N)
    _ ≤ 160 * B * (33 * N * B) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 5280 * (N * B ^ 2) := by ring
    _ ≤ (1000000000 / 131072) * (N * B ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (1000000000 * (B / δ) ^ 3) * (r * h ^ 2) := by
      dsimp [r, h]
      field_simp
      ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cosine_peak_count' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cosine_peak_count
