module

public import LegendreConjecture.UniformWindows
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An absolute bound on the one-sided kernel sum from unit-bin mass. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real Finset MeasureTheory intervalIntegral

private theorem abs_fullKernel_le_one (u : ℝ) : |fullKernel u| ≤ 1 := by
  have hw : Continuous weight := by unfold weight; fun_prop
  have hk : Continuous (kernel u) := by unfold kernel; fun_prop
  have hab : (0 : ℝ) ≤ 2 * π := by positivity
  unfold fullKernel
  calc
    _ ≤ ∫ t in (0 : ℝ)..2 * π, |weight t * kernel u t| := abs_integral_le_integral_abs hab
    _ ≤ ∫ t in (0 : ℝ)..2 * π, (t * weight t) / π := by
      apply integral_mono_on hab ((hw.mul hk).abs.intervalIntegrable _ _)
        ((continuous_id.mul hw).div_const π |>.intervalIntegrable _ _)
      intro t ht
      have hwt : 0 ≤ weight t := div_nonneg (sub_nonneg.mpr (cos_le_one t)) (by positivity)
      have hdiv : 0 ≤ t / π := div_nonneg ht.1 pi_pos.le
      change |weight t * (t / π * sinc (t * u))| ≤ (t * weight t) / π
      rw [abs_mul, abs_mul, abs_of_nonneg hwt, abs_of_nonneg hdiv]
      calc
        _ ≤ weight t * (t / π * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_sinc_le_one _) hdiv) hwt
        _ = _ := by rw [mul_one, ← mul_div_assoc, mul_comm (weight t) t]
    _ = 1 := by
      rw [intervalIntegral.integral_div, show (∫ t in (0 : ℝ)..2 * π, t * weight t) = π from
        integral_oneSidedWeight_moment, div_self pi_ne_zero]

private theorem abs_fullKernel_le_decay {u : ℝ} (hu : 1 < |u|) :
    |fullKernel u| ≤ 4 / u ^ 2 := by
  have hu0 : 0 < u ^ 2 := zero_lt_one.trans ((one_lt_sq_iff_one_lt_abs u).2 hu)
  by_cases hsmall : |u| ≤ 2
  · refine (abs_fullKernel_le_one u).trans ?_
    rw [le_div_iff₀ hu0, one_mul, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg u) hsmall 2).trans_eq (by norm_num)
  have hu4 : 4 ≤ u ^ 2 := by
    rw [← sq_abs]
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ |u| ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt (lt_of_not_ge hsmall)) 2
  have hπ : 1 ≤ π ^ 2 := by
    have h : 1 < |π| := by rw [abs_of_pos pi_pos]; linarith [pi_gt_three]
    exact ((one_lt_sq_iff_one_lt_abs π).2 h).le
  have hden : u ^ 2 ≤ 2 * π ^ 2 * u ^ 2 * (u ^ 2 - 1) := by
    calc
      _ ≤ u ^ 2 * (2 * π ^ 2 * (u ^ 2 - 1)) :=
        le_mul_of_one_le_right hu0.le (one_le_mul_of_one_le_of_one_le
          (by linarith only [hπ]) (by linarith only [hu4]))
      _ = _ := by ring
  have hkernel : fullKernel u = (1 - cos (2 * π * u)) / (2 * π ^ 2 * u ^ 2 * (1 - u ^ 2)) :=
    integral_oneSidedKernel_eq u hu
  rw [abs_of_nonpos (fullKernel_nonpos hu), hkernel,
    show 1 - u ^ 2 = -(u ^ 2 - 1) by ring, mul_neg, div_neg, neg_neg]
  exact div_le_div₀ (by norm_num) (by linarith only [neg_one_le_cos (2 * π * u)]) hu0 hden

/-- Uniform mass bounds in unit bins control the absolute sum against the full kernel. -/
theorem kernel_mass {ι : Type*} (S : Finset ι) (b u : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i ∈ S, 0 ≤ b i)
    (hbin : ∀ U ⊆ S, ∀ x : ℝ, (∑ i ∈ U with x ≤ u i ∧ u i ≤ x + 1, b i) ≤ B) :
    |∑ i ∈ S, b i * fullKernel (u i)| ≤ 20 * B := by
  let I := S.filter fun i ↦ |u i| ≤ 1
  let E := S.filter fun i ↦ ¬ |u i| ≤ 1
  have hIS : I ⊆ S := filter_subset _ _
  have hES : E ⊆ S := filter_subset _ _
  have hbI (i : ι) (hi : i ∈ I) : 0 ≤ b i := hb i (hIS hi)
  have hbE (i : ι) (hi : i ∈ E) : 0 ≤ b i := hb i (hES hi)
  have hleft : (∑ i ∈ I with u i ≤ 0, b i) ≤ B := by
    have h := hbin I hIS (-1)
    norm_num at h
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ ↦ hbI i (mem_filter.mp hi).1)).trans h
    intro i hi
    obtain ⟨hiI, hi0⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiI, (abs_le.mp (mem_filter.mp hiI).2).1, hi0⟩
  have hright : (∑ i ∈ I with ¬ u i ≤ 0, b i) ≤ B := by
    have h := hbin I hIS 0
    norm_num at h
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ ↦ hbI i (mem_filter.mp hi).1)).trans h
    intro i hi
    obtain ⟨hiI, hi0⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiI, (lt_of_not_ge hi0).le, (abs_le.mp (mem_filter.mp hiI).2).2⟩
  have hinner : (∑ i ∈ I, |b i * fullKernel (u i)|) ≤ 2 * B := by
    calc
      _ ≤ ∑ i ∈ I, b i := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hbI i hi)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_fullKernel_le_one _) (hbI i hi)
      _ ≤ _ := by
        rw [← sum_filter_add_sum_filter_not I (fun i ↦ u i ≤ 0), two_mul]
        exact add_le_add hleft hright
  have hE (i : ι) (hi : i ∈ E) : 1 < |u i| := lt_of_not_ge (mem_filter.mp hi).2
  have hmass := exterior_mass_of_bins E b u hbE hB (hbin E hES) hE
  have houter : (∑ i ∈ E, |b i * fullKernel (u i)|) ≤ 16 * B := by
    calc
      _ ≤ ∑ i ∈ E, 4 * (b i / u i ^ 2) := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hbE i hi)]
        calc
          _ ≤ b i * (4 / u i ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_fullKernel_le_decay (hE i hi)) (hbE i hi)
          _ = _ := by ring
      _ = 4 * ∑ i ∈ E, b i / u i ^ 2 := (mul_sum ..).symm
      _ ≤ _ := by linarith only [hmass]
  calc
    _ ≤ ∑ i ∈ S, |b i * fullKernel (u i)| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ i ∈ I, |b i * fullKernel (u i)|) + ∑ i ∈ E, |b i * fullKernel (u i)| :=
      (sum_filter_add_sum_filter_not S (fun i ↦ |u i| ≤ 1) _).symm
    _ ≤ 20 * B := by linarith only [hinner, houter, hB]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.kernel_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.kernel_mass
