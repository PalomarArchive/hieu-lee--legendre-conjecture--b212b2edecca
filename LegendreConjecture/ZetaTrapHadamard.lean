module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The real part of the Hadamard logarithmic derivative, with its constant fixed by symmetry. -/

@[expose] public section

namespace ZetaPrimeTrap

open Complex Filter
open scoped ComplexConjugate Topology

/-- The entire Riemann xi function, including the removable values at zero and one. -/
noncomputable def xi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

/-- The zeros in the canonical product, indexed by location with a separate multiplicity. -/
def NontrivialZero :=
  {ρ : ℂ // riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1}

noncomputable def hadamardTerm (s : ℂ) (ρ : NontrivialZero) : ℂ :=
  (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * ((s - ρ.1)⁻¹ + ρ.1⁻¹)

/-- The genus-one logarithmic derivative of the canonical product for xi. The same
constant and the same absolutely summable (unordered) series apply at all regular points. -/
def XiHadamardLogDerivative : Prop :=
  ∃ b : ℂ, ∀ s : ℂ, xi s ≠ 0 →
    Summable (hadamardTerm s) ∧ logDeriv xi s = b + ∑' ρ, hadamardTerm s ρ

theorem xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1).div_const 2

theorem xi_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  unfold xi
  rw [completedRiemannZeta_eq]
  have hm : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp
  ring

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [xi, map_ofNat]
  rcases eq_or_ne s 1 with rfl | h1
  · simp [xi, map_ofNat]
  have hc0 : conj s ≠ 0 := by simpa using h0
  have hc1 : conj s ≠ 1 := by
    intro h
    exact h1 (by simpa only [conj_conj, map_one] using congrArg conj h)
  rw [xi_eq_completed hc0 hc1, xi_eq_completed h0 h1, completedRiemannZeta_conj]
  simp [map_ofNat]

/-- Functional equation and conjugation force the real part of ξ′/ξ to vanish on the
critical line wherever ξ is nonzero. -/
theorem xi_logDeriv_re_eq_zero {s : ℂ} (hs : s.re = 1 / 2) :
    (logDeriv xi s).re = 0 := by
  have heq : conj s = 1 - s := by
    apply Complex.ext
    · norm_num [hs]
    · simp
  have hv : conj (xi s) = xi s := by
    rw [← xi_conj, heq, xi_one_sub]
  have hfun : (fun z : ℂ ↦ conj (xi (conj z))) = xi := by
    funext z
    rw [xi_conj, conj_conj]
  have hd : conj (deriv xi (conj s)) = deriv xi s := by
    have h := ((xi_differentiable (conj s)).hasDerivAt).conj_conj
    change HasDerivAt (fun z : ℂ ↦ conj (xi (conj z)))
      (conj (deriv xi (conj s))) (conj (conj s)) at h
    rw [conj_conj, hfun] at h
    exact h.deriv.symm
  have hf : (fun z : ℂ ↦ xi (1 - z)) = xi := funext xi_one_sub
  have h := ((xi_differentiable (1 - s)).hasDerivAt).comp s
    ((hasDerivAt_id' s).const_sub 1)
  have hneg : deriv xi s = -deriv xi (1 - s) := by
    rw [mul_neg, mul_one] at h
    change HasDerivAt (fun z : ℂ ↦ xi (1 - z)) (-deriv xi (1 - s)) s at h
    rw [hf] at h
    exact h.deriv
  have hconj : conj (deriv xi s) = -deriv xi s := by
    rw [heq] at hd
    calc
      conj (deriv xi s) = -conj (deriv xi (1 - s)) := by rw [hneg, map_neg]
      _ = -deriv xi s := by rw [hd]
  have hr := congrArg Complex.re (show conj (logDeriv xi s) = -(logDeriv xi s) by
    simp only [logDeriv_apply, map_div₀, hconj, hv, neg_div])
  simp only [conj_re, neg_re] at hr
  linarith

private theorem ne_neg_nat_half {s : ℂ} (hs : 0 < s.re) (n : ℕ) : s / 2 ≠ -(n : ℂ) := by
  intro h
  have hh := congrArg Complex.re h
  simp only [div_ofNat_re, neg_re, natCast_re] at hh
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem xi_ne_zero_of_zeta_ne_zero {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) : xi s ≠ 0 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [xi_eq_completed h0 h1]
  have hL : completedRiemannZeta s ≠ 0 := by
    intro h
    exact hz (by rw [riemannZeta_def_of_ne_zero h0, h, zero_div])
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) hL) (by norm_num)

theorem xi_logDeriv_eq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv xi s = logDeriv riemannZeta s + (s⁻¹ + (s - 1)⁻¹ -
      (Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2) := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have hg : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hl : completedRiemannZeta s ≠ 0 := by
    intro h
    exact hz (by rw [riemannZeta_def_of_ne_zero h0, h, zero_div])
  have hs' : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := ne_neg_nat_half hs
  have hpow : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2))
      (-(1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi) s := by
    have hd : HasDerivAt (fun z : ℂ ↦ -z / 2) (-1 / 2) s :=
      ((hasDerivAt_id' s).neg).div_const 2
    convert hd.const_cpow (c := (Real.pi : ℂ))
      (Or.inl (ofReal_ne_zero.mpr Real.pi_pos.ne')) using 1
    ring
  have hdG : DifferentiableAt ℂ (fun z : ℂ ↦ Gamma (z / 2)) s :=
    (differentiableAt_Gamma _ hs').comp s (by fun_prop)
  have hG : DifferentiableAt ℂ Gammaℝ s := hpow.differentiableAt.mul hdG
  have hI : DifferentiableAt ℂ (fun w : ℂ ↦ w) s := (hasDerivAt_id' s).differentiableAt
  have hshift : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) s := by fun_prop
  have hxi : xi =ᶠ[𝓝 s] (fun z ↦ (z * (z - 1) * completedRiemannZeta z) / 2) := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with z hz0 hz1
    exact xi_eq_completed hz0 hz1
  have hzeta : riemannZeta =ᶠ[𝓝 s] (fun z ↦ completedRiemannZeta z / Gammaℝ z) := by
    filter_upwards [eventually_ne_nhds h0] with z hz0 using riemannZeta_def_of_ne_zero hz0
  have hL := differentiableAt_completedZeta h0 h1
  have hconst : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hp : logDeriv (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s =
      -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_apply, hpow.deriv, Complex.ofReal_log Real.pi_pos.le]
    field_simp
  have hgamma : logDeriv Gammaℝ s =
      -(Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2 := by
    rw [show Gammaℝ = (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2)) from rfl,
      logDeriv_fun_mul (f := fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2))
        (g := fun z : ℂ ↦ Gamma (z / 2)) _ hconst (Gamma_ne_zero hs') hpow.differentiableAt hdG, hp,
      ((hasDerivAt_id' s).div_const 2).logDeriv_Gamma hs']
    ring
  rw [(logDeriv_congr_nhds hxi).eq_of_nhds,
    (logDeriv_congr_nhds hzeta).eq_of_nhds,
    logDeriv_fun_div _ hl hg hL hG, hgamma,
    logDeriv_fun_div (f := fun z : ℂ ↦ z * (z - 1) * completedRiemannZeta z)
      (g := fun _ ↦ 2) s (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) hl)
      (by norm_num) ((hI.mul hshift).mul hL) (differentiableAt_const 2),
    logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1)) (g := completedRiemannZeta) s
      (mul_ne_zero h0 (sub_ne_zero.mpr h1)) hl (hI.mul hshift) hL,
    logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) s
      h0 (sub_ne_zero.mpr h1) hI hshift]
  simp [logDeriv_apply, one_div]
  ring

/-- Each real summand of ξ′/ξ under RH is a Poisson kernel with analytic multiplicity. -/
noncomputable def zeroKernel (s : ℂ) (ρ : NontrivialZero) : ℝ :=
  (analyticOrderNatAt riemannZeta ρ.1 : ℝ) * (s.re - 1 / 2) /
    ((s.re - 1 / 2)^2 + (s.im - ρ.1.im)^2)

private theorem nontrivialZero_re (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    ρ.1.re = 1 / 2 :=
  rh ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2

private theorem hadamardTerm_re_sub (rh : RiemannHypothesis) {s w : ℂ}
    (hw : w.re = 1 / 2) (ρ : NontrivialZero) :
    (hadamardTerm s ρ - hadamardTerm w ρ).re = zeroKernel s ρ := by
  simp only [hadamardTerm, zeroKernel, sub_re, mul_re, natCast_re, natCast_im, add_re,
    inv_re, normSq_apply, sub_im, nontrivialZero_re rh ρ, hw, sub_self, zero_div, zero_add,
    zero_mul, sub_zero]
  ring

/-- Subtracting the logarithmic derivative at any regular point on the critical line
eliminates both the Hadamard constant and every canonical-product correction individually. -/
theorem xi_logDeriv_re_eq_tsum (rh : RiemannHypothesis) (h : XiHadamardLogDerivative)
    {s w : ℂ} (hs : xi s ≠ 0) (hw : xi w ≠ 0) (hre : w.re = 1 / 2) :
    Summable (zeroKernel s) ∧ (logDeriv xi s).re = ∑' ρ, zeroKernel s ρ := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨hsum, hes⟩ := hb s hs
  obtain ⟨hwsum, hew⟩ := hb w hw
  have hsub := hsum.sub hwsum
  have heq : (fun ρ ↦ reCLM (hadamardTerm s ρ - hadamardTerm w ρ)) = zeroKernel s :=
    funext (hadamardTerm_re_sub rh hre)
  constructor
  · rw [← heq]
    exact reCLM.summable hsub
  · rw [← heq, ← reCLM.map_tsum hsub, hsum.tsum_sub hwsum]
    change (logDeriv xi s).re = ((∑' ρ, hadamardTerm s ρ) - ∑' ρ, hadamardTerm w ρ).re
    have ha := xi_logDeriv_re_eq_zero hre
    rw [hew, add_re] at ha
    rw [hes, add_re, sub_re]
    linarith

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.xi_logDeriv_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.xi_logDeriv_eq

/-- info: 'ZetaPrimeTrap.xi_logDeriv_re_eq_tsum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.xi_logDeriv_re_eq_tsum
