module

public import LegendreConjecture.PairRatioDifferentiation

import LegendreConjecture.ZetaHalfPlane
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cauchy transfer for the dyadic zeta-ratios error

Gou–Wang–Xu (5.6) bounds the differentiated error by applying Cauchy's estimate in
each numerator shift. The input from Proposition A.4 is a uniform little-o bound
on the original ratios error. We keep the continuation and the identification
of the main-term derivative separate from that size bound.
-/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Filter Metric Set
open scoped Topology

private theorem diffContOnCl_of_analyticOnNhd_disk {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) : DiffContOnCl ℂ f (ball 0 R) :=
  ⟨fun x hx ↦ (hf x (ball_subset_closedBall hx)).differentiableAt.differentiableWithinAt,
    hf.continuousOn.mono closure_ball_subset_closedBall⟩

private theorem analyticAt_partial_right {f : ℂ × ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f (u, 0)) :
    AnalyticAt ℂ (fun w ↦ deriv (fun v ↦ f (w, v)) 0) u := by
  let i : ℂ → ℂ × ℂ := fun w ↦ (w, 0)
  let L := ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)
  have hi : AnalyticAt ℂ i u := by dsimp [i]; fun_prop
  have hfu : AnalyticAt ℂ f (i u) := hf
  have hg : AnalyticAt ℂ (fun w ↦ L (fderiv ℂ f (i w))) u :=
    (L.analyticAt (fderiv ℂ f (i u))).comp
      (f := fun w : ℂ ↦ fderiv ℂ f (i w)) (hfu.fderiv.comp hi)
  apply hg.congr
  have hf' : ∀ᶠ w in 𝓝 u, AnalyticAt ℂ f (i w) :=
    hi.continuousAt.eventually hfu.eventually_analyticAt
  filter_upwards [hf'] with w hw
  have hv : HasDerivAt (fun v : ℂ ↦ (w, v)) (0, 1) 0 := by
    exact HasDerivAt.prodMk (hasDerivAt_const (0 : ℂ) w) (hasDerivAt_id (0 : ℂ))
  exact (hw.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hv).deriv.symm

private theorem norm_mixedDeriv_le_of_forall_mem_sphere_norm_le {f : ℂ → ℂ → ℂ} {R C : ℝ}
    (hR : 0 < R) (h₁ : ∀ u ∈ sphere 0 R, DiffContOnCl ℂ (f u) (ball 0 R))
    (h₂ : DiffContOnCl ℂ (fun u ↦ deriv (f u) 0) (ball 0 R))
    (hC : ∀ u ∈ sphere 0 R, ∀ v ∈ sphere 0 R, ‖f u v‖ ≤ C) :
    ‖deriv (fun u ↦ deriv (f u) 0) 0‖ ≤ C / R ^ 2 := by
  rw [pow_two, ← div_div]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR h₂ fun u hu ↦
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (h₁ u hu) (hC u hu)

/-- The fixed radius of the numerator disks in the qualitative ratios hypothesis. -/
@[expose] noncomputable def pairNumeratorRadius : ℝ := 1 / 100

/-- The local arithmetic factor of the undifferentiated zeta-ratios model (2.1). -/
@[expose] noncomputable def pairZetaArithmeticFactor (a b c d : ℂ) (p : Nat.Primes) : ℂ :=
  let x : ℂ := (p : ℕ)
  (1 - x ^ (-(c + d))) * (1 - x ^ (-(a + d)) - x ^ (-(b + c)) + x ^ (-(c + d))) /
    ((1 - x ^ (-(a + d))) * (1 - x ^ (-(b + c))))

/-- Reciprocal zeta with its removable value at the pole of zeta. -/
@[expose] noncomputable def pairReciprocalZeta (s : ℂ) : ℂ :=
  if s = 1 then 0 else (riemannZeta s)⁻¹

/-- The reciprocal has derivative one at the pole, since the residue of zeta is one. -/
theorem hasDerivAt_pairReciprocalZeta_one : HasDerivAt pairReciprocalZeta 1 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h := riemannZeta_residue_one.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  rw [inv_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ (1 : ℂ) := by simpa using hs
  simp [slope_def_module, pairReciprocalZeta, hs', smul_eq_mul, mul_comm]

private theorem analyticAt_pairReciprocalZeta_one (rh : RiemannHypothesis) :
    AnalyticAt ℂ pairReciprocalZeta 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    hasDerivAt_pairReciprocalZeta_one.continuousAt
  have h : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ), 1 / 2 < s.re :=
    Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (1 / 2 : ℝ) < (1 : ℂ).re by norm_num))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs'
  have hs₁ : s ≠ (1 : ℂ) := by simpa using hs'
  have hζ := (differentiableAt_riemannZeta hs₁).inv (zetaZeroFree_of_riemannHypothesis rh _ hs)
  apply hζ.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hs₁] with t ht
  change t ≠ (1 : ℂ) at ht
  simp [pairReciprocalZeta, ht]

/-- The undifferentiated zeta Euler model (2.2), away from its poles. -/
@[expose] noncomputable def pairZetaEulerModel (a b c d : ℂ) : ℂ :=
  (riemannZeta (a + b) * riemannZeta (c + d) *
    pairReciprocalZeta (a + d) * pairReciprocalZeta (b + c)) *
    ∏' p : Nat.Primes, pairZetaArithmeticFactor a b c d p

/-- The swapped main term with the two vanishing reciprocal zeta factors removed. -/
@[expose] noncomputable def pairRatioSwappedAmplitude (H r : ℝ) (u v : ℂ) : ℂ :=
  let s : ℂ := (1 / 2 + pairSigma H : ℝ)
  let t := s + r * I
  let z := pairRatioShift H r + u + v
  pairW H z * riemannZeta (1 - z) * riemannZeta (1 + pairRatioShift H r) *
    ∏' p : Nat.Primes, pairZetaArithmeticFactor (1 - t - v) (1 - s - u) s t p

private theorem pairZetaArithmeticFactor_reflected_center {s t : ℂ} (p : Nat.Primes) :
    pairZetaArithmeticFactor (1 - t) (1 - s) s t p =
      1 - pairEulerTerm (s + t - 1) p := by
  let x : ℂ := (p : ℕ)
  have hx0 : x ≠ 0 := by
    change ((p : ℕ) : ℂ) ≠ 0
    exact_mod_cast p.property.ne_zero
  have hx1 : x - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    change ((p : ℕ) : ℂ) ≠ 1
    exact_mod_cast p.property.ne_one
  have hdiv : 1 - x⁻¹ ≠ 0 := by
    rw [show 1 - x⁻¹ = (x - 1) / x by field_simp]
    exact div_ne_zero hx1 hx0
  have he : -(s + t) = -1 + -(s + t - 1) := by ring
  unfold pairZetaArithmeticFactor pairEulerTerm
  simp only [sub_add_cancel]
  change (1 - x ^ (-(s + t))) * (1 - x ^ (-1 : ℂ) - x ^ (-1 : ℂ) + x ^ (-(s + t))) /
    ((1 - x ^ (-1 : ℂ)) * (1 - x ^ (-1 : ℂ))) =
    1 - ((x ^ (-(s + t - 1)) - 1) / (x - 1)) ^ 2
  rw [he, cpow_add _ _ hx0]
  simp only [cpow_neg_one]
  field_simp
  ring

private theorem pairRatioSwappedAmplitude_zero (H r : ℝ) :
    pairRatioSwappedAmplitude H r 0 0 =
      pairW H (pairRatioShift H r) * pairC₁ (pairRatioShift H r) := by
  let s : ℂ := (1 / 2 + pairSigma H : ℝ)
  let t : ℂ := s + r * I
  have he : s + t - 1 = pairRatioShift H r := by
    simp only [s, t, pairRatioShift, ofReal_add, ofReal_div, ofReal_mul, ofReal_one, ofReal_ofNat]
    ring
  have hp : (∏' p : Nat.Primes, pairZetaArithmeticFactor (1 - t) (1 - s) s t p) =
      ∏' p : Nat.Primes, (1 - pairEulerTerm (pairRatioShift H r) p) := by
    congr 1
    funext p
    rw [pairZetaArithmeticFactor_reflected_center, he]
  simp only [pairRatioSwappedAmplitude, add_zero, sub_zero, pairC₁]
  change _ * _ * _ * (∏' p : Nat.Primes, pairZetaArithmeticFactor (1 - t) (1 - s) s t p) = _
  rw [hp]
  ring

/-- The swapped main term in the dyadic model. -/
@[expose] noncomputable def pairRatioSwapped (H r : ℝ) (u v : ℂ) : ℂ :=
  pairReciprocalZeta (1 - u) * pairReciprocalZeta (1 - v) * pairRatioSwappedAmplitude H r u v

/-- The two zeros of reciprocal zeta force the derivatives of the swapped term
to fall on those factors, leaving the amplitude evaluated at zero. -/
theorem mixedDeriv_pairRatioSwapped (H r : ℝ)
    (hA : AnalyticAt ℂ (Function.uncurry (pairRatioSwappedAmplitude H r)) (0, 0)) :
    deriv (fun u ↦ deriv (pairRatioSwapped H r u) 0) 0 =
      pairW H (pairRatioShift H r) * pairC₁ (pairRatioShift H r) := by
  let q (u : ℂ) := pairReciprocalZeta (1 - u)
  have hq : HasDerivAt q (-1) 0 := by
    simpa [q, Function.comp_def, smul_eq_mul] using
      hasDerivAt_pairReciprocalZeta_one.scomp_of_eq (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_sub 1) (by simp)
  have hq₀ : q 0 = 0 := by simp [q, pairReciprocalZeta]
  have hmap : Continuous (fun u : ℂ ↦ (u, (0 : ℂ))) := by fun_prop
  have hnear : ∀ᶠ u in 𝓝 (0 : ℂ),
      AnalyticAt ℂ (Function.uncurry (pairRatioSwappedAmplitude H r)) (u, 0) :=
    hmap.continuousAt.eventually hA.eventually_analyticAt
  have he : (fun u ↦ deriv (fun v ↦ q u * q v * pairRatioSwappedAmplitude H r u v) 0)
      =ᶠ[𝓝 0] (fun u ↦ (q u * (-1)) * pairRatioSwappedAmplitude H r u 0) := by
    filter_upwards [hnear] with u hu
    have ha : AnalyticAt ℂ (pairRatioSwappedAmplitude H r u) 0 := hu.comp (by fun_prop)
    have hq' := hq.const_mul (q u)
    rw [deriv_fun_mul hq'.differentiableAt ha.differentiableAt, hq'.deriv]
    simp [hq₀]
  have ha : AnalyticAt ℂ (fun u ↦ pairRatioSwappedAmplitude H r u 0) 0 :=
    hA.comp (f := fun u : ℂ ↦ (u, (0 : ℂ))) (by fun_prop)
  change deriv (fun u ↦ deriv (fun v ↦ q u * q v * pairRatioSwappedAmplitude H r u v) 0) 0 = _
  rw [he.deriv_eq, ← pairRatioSwappedAmplitude_zero]
  have hq' := hq.mul_const (-1)
  rw [deriv_fun_mul hq'.differentiableAt ha.differentiableAt, hq'.deriv]
  simp [hq₀]

/-- The unswapped main term in the dyadic model. -/
@[expose] noncomputable def pairRatioUnswapped (H r : ℝ) (u v : ℂ) : ℂ :=
  let s : ℂ := (1 / 2 + pairSigma H : ℝ)
  let t := s + r * I
  (H : ℂ) * pairZetaEulerModel (s + u) (t + v) s t

/-- The difference of the paper's endpoint main terms in (5.2), off the cancellation divisor. -/
@[expose] noncomputable def pairRatioMainTermRaw (H r : ℝ) (u v : ℂ) : ℂ :=
  pairRatioUnswapped H r u v + pairRatioSwapped H r u v

/-- The exact undifferentiated error (5.2) for the jointly continued main term. -/
@[expose] noncomputable def pairRatioUndifferentiatedError
    (main : ℝ → ℝ → ℂ → ℂ → ℂ) (H r : ℝ) (u v : ℂ) : ℂ :=
  pairZetaRatioIntegral H r u v - main H r u v

/-- The analytic inputs concerning the two main terms, independently of the ratios error.
Agreement off the singular divisor specifies the continuation. Near the origin, the unswapped
term and the regular amplitude of the swapped term are holomorphic. -/
@[expose] def PairRatioMainTermAnalysis (main : ℝ → ℝ → ℂ → ℂ → ℂ) : Prop :=
  ∀ᶠ H : ℝ in atTop, ∀ r : ℝ, |r| ≤ 16 * Real.pi * Real.log H →
    (∀ u ∈ closedBall 0 pairNumeratorRadius, ∀ v ∈ closedBall 0 pairNumeratorRadius,
      pairRatioShift H r + u + v ≠ 0 → main H r u v = pairRatioMainTermRaw H r u v) ∧
    AnalyticOnNhd ℂ (Function.uncurry (main H r))
      (closedBall 0 pairNumeratorRadius ×ˢ closedBall 0 pairNumeratorRadius) ∧
    AnalyticAt ℂ (Function.uncurry (pairRatioUnswapped H r)) (0, 0) ∧
    AnalyticAt ℂ (Function.uncurry (pairRatioSwappedAmplitude H r)) (0, 0)

/-- The mixed derivative of the continuation is the sum of the two model coefficients. -/
theorem mixedDeriv_pairRatioMainTerm
    (rh : RiemannHypothesis) {H r : ℝ} (hσ : 0 < pairSigma H) {main : ℂ → ℂ → ℂ}
    (hagree : ∀ u ∈ closedBall 0 pairNumeratorRadius, ∀ v ∈ closedBall 0 pairNumeratorRadius,
      pairRatioShift H r + u + v ≠ 0 → main u v = pairRatioMainTermRaw H r u v)
    (hU : AnalyticAt ℂ (Function.uncurry (pairRatioUnswapped H r)) (0, 0))
    (hA : AnalyticAt ℂ (Function.uncurry (pairRatioSwappedAmplitude H r)) (0, 0))
    (hP : deriv (fun u ↦ deriv (pairRatioUnswapped H r u) 0) 0 =
      (H : ℂ) * pairP₁ (pairRatioShift H r)) :
    deriv (fun u ↦ deriv (main u) 0) 0 =
      (H : ℂ) * pairP₁ (pairRatioShift H r) +
        pairW H (pairRatioShift H r) * pairC₁ (pairRatioShift H r) := by
  have hne : pairRatioShift H r ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [pairRatioShift] at hr
    linarith
  have hmap : Continuous (fun p : ℂ × ℂ ↦ pairRatioShift H r + p.1 + p.2) := by fun_prop
  have hnear : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), pairRatioShift H r + p.1 + p.2 ≠ 0 :=
    hmap.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using hne))
  have hdisc : ∀ᶠ u : ℂ in 𝓝 0, u ∈ closedBall 0 pairNumeratorRadius :=
    closedBall_mem_nhds (0 : ℂ) (by norm_num [pairNumeratorRadius])
  have he : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), main p.1 p.2 = pairRatioMainTermRaw H r p.1 p.2 := by
    have h := Filter.Eventually.prod_mk hdisc hdisc
    rw [← nhds_prod_eq] at h
    filter_upwards [h, hnear] with p hp hp'
    exact hagree p.1 hp.1 p.2 hp.2 hp'
  rw [nhds_prod_eq] at he
  have hder : (fun u ↦ deriv (main u) 0) =ᶠ[𝓝 0]
      (fun u ↦ deriv (pairRatioMainTermRaw H r u) 0) :=
    he.curry.mono fun u h ↦ Filter.EventuallyEq.deriv_eq
      (show main u =ᶠ[𝓝 0] pairRatioMainTermRaw H r u from h)
  have hfst : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.1) (0, 0) := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.2) (0, 0) := analyticAt_snd
  have hconst : AnalyticAt ℂ (fun _ : ℂ × ℂ ↦ (1 : ℂ)) (0, 0) := analyticAt_const
  have hq₁ : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ pairReciprocalZeta (1 - p.1)) (0, 0) :=
    (analyticAt_pairReciprocalZeta_one rh).fun_comp_of_eq (hconst.fun_sub hfst) (by simp)
  have hq₂ : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ pairReciprocalZeta (1 - p.2)) (0, 0) :=
    (analyticAt_pairReciprocalZeta_one rh).fun_comp_of_eq (hconst.fun_sub hsnd) (by simp)
  have hS : AnalyticAt ℂ (Function.uncurry (pairRatioSwapped H r)) (0, 0) :=
    (hq₁.mul hq₂).mul hA
  have hleft : Continuous (fun u : ℂ ↦ (u, (0 : ℂ))) := by fun_prop
  have hU' : ∀ᶠ u : ℂ in 𝓝 0, AnalyticAt ℂ (Function.uncurry (pairRatioUnswapped H r)) (u, 0) :=
    hleft.continuousAt.eventually hU.eventually_analyticAt
  have hS' : ∀ᶠ u : ℂ in 𝓝 0, AnalyticAt ℂ (Function.uncurry (pairRatioSwapped H r)) (u, 0) :=
    hleft.continuousAt.eventually hS.eventually_analyticAt
  have hsum : (fun u ↦ deriv (pairRatioMainTermRaw H r u) 0) =ᶠ[𝓝 0]
      (fun u ↦ deriv (pairRatioUnswapped H r u) 0 + deriv (pairRatioSwapped H r u) 0) := by
    filter_upwards [hU', hS'] with u hu hs
    have hv : AnalyticAt ℂ (fun v : ℂ ↦ (u, v)) 0 := by fun_prop
    have hu₀ : AnalyticAt ℂ (pairRatioUnswapped H r u) 0 := hu.comp hv
    have hs₀ : AnalyticAt ℂ (pairRatioSwapped H r u) 0 := hs.comp hv
    change deriv (fun v ↦ pairRatioUnswapped H r u v + pairRatioSwapped H r u v) 0 = _
    exact deriv_fun_add hu₀.differentiableAt hs₀.differentiableAt
  have hUd : DifferentiableAt ℂ (fun u ↦ deriv (pairRatioUnswapped H r u) 0) 0 :=
    (analyticAt_partial_right hU).differentiableAt
  have hSd : DifferentiableAt ℂ (fun u ↦ deriv (pairRatioSwapped H r u) 0) 0 :=
    (analyticAt_partial_right hS).differentiableAt
  rw [hder.deriv_eq, hsum.deriv_eq, deriv_fun_add hUd hSd, hP]
  exact congrArg (fun w ↦ (H : ℂ) * pairP₁ (pairRatioShift H r) + w)
    (mixedDeriv_pairRatioSwapped H r hA)

/-- The uniform o(H) hypothesis in Proposition A.4 restricted to the shift range used here. -/
@[expose] def PairRatioUniformError (main : ℝ → ℝ → ℂ → ℂ → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ H : ℝ in atTop, ∀ r : ℝ, |r| ≤ 16 * Real.pi * Real.log H →
    ∀ u ∈ closedBall 0 pairNumeratorRadius, ∀ v ∈ closedBall 0 pairNumeratorRadius,
      ‖pairRatioUndifferentiatedError main H r u v‖ ≤ ε * H

/-- Equation (5.6) for the actual error of `PairDerivative.lean`. -/
theorem norm_pairRatioError_le_of_cauchy (rh : RiemannHypothesis) {H r R B : ℝ}
    (hH : 0 < H) (hσ₀ : 0 < pairSigma H) (hR₀ : 0 < R) (hR : pairSigma H + R < 1 / 2)
    {main : ℂ → ℂ → ℂ}
    (hmain : AnalyticOnNhd ℂ (Function.uncurry main) (closedBall 0 R ×ˢ closedBall 0 R))
    (hmodel : deriv (fun u ↦ deriv (main u) 0) 0 =
      (H : ℂ) * pairP₁ (pairRatioShift H r) +
        pairW H (pairRatioShift H r) * pairC₁ (pairRatioShift H r))
    (hB : ∀ u ∈ sphere 0 R, ∀ v ∈ sphere 0 R, ‖pairZetaRatioIntegral H r u v - main u v‖ ≤ B) :
    ‖pairRatioError H r‖ ≤ B / R ^ 2 := by
  obtain ⟨hactual, hactual'⟩ := analyticOnNhd_pairZetaRatioIntegral rh (r := r) hH hσ₀ hR₀ hR
  let err (u v : ℂ) := pairZetaRatioIntegral H r u v - main u v
  have hm (u) (hu : u ∈ closedBall (0 : ℂ) R) : AnalyticOnNhd ℂ (main u) (closedBall 0 R) := by
    intro v hv
    have hmap : AnalyticAt ℂ (fun w : ℂ ↦ (u, w)) v := by fun_prop
    exact (hmain (u, v) ⟨hu, hv⟩).comp hmap
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR₀.le
  have hσ₁ : pairSigma H < 1 / 2 := by linarith
  have hsub := closedBall_subset_pairNumeratorRegion hR
  have hinner (u : ℂ) (hu : u ∈ closedBall 0 R) :
      (fun w ↦ deriv (err w) 0) =ᶠ[𝓝 u]
        (fun w ↦ deriv (pairZetaRatioIntegral H r w) 0 - deriv (main w) 0) := by
    have hmap : Continuous (fun w : ℂ ↦ (w, (0 : ℂ))) := by fun_prop
    have hmNear : ∀ᶠ w in 𝓝 u, AnalyticAt ℂ (Function.uncurry main) (w, 0) :=
      hmap.continuousAt.eventually (hmain (u, 0) ⟨hu, hzero⟩).eventually_analyticAt
    filter_upwards [(isOpen_pairNumeratorRegion _).mem_nhds (hsub hu), hmNear] with w hw hw'
    have hright :=
      analyticOnNhd_pairZetaRatioIntegral_right rh (r := r) hH hσ₀ hσ₁ hw 0 (hsub hzero)
    have hslice : AnalyticAt ℂ (fun v ↦ main w v) 0 := hw'.comp (by fun_prop)
    exact deriv_fun_sub hright.differentiableAt hslice.differentiableAt
  have hm' : AnalyticOnNhd ℂ (fun u ↦ deriv (main u) 0) (closedBall 0 R) :=
    fun u hu ↦ analyticAt_partial_right (hmain (u, 0) ⟨hu, hzero⟩)
  have he : deriv (fun u ↦ deriv (err u) 0) 0 = pairRatioError H r := by
    rw [(hinner 0 hzero).deriv_eq,
      deriv_fun_sub (hactual' 0 hzero).differentiableAt (hm' 0 hzero).differentiableAt, hmodel,
      mixedDeriv_pairZetaRatioIntegral rh (r := r) hH hσ₀ hσ₁]
    simp only [pairRatioError]
    ring
  rw [← he]
  refine norm_mixedDeriv_le_of_forall_mem_sphere_norm_le hR₀ ?_ ?_ hB
  · intro u hu
    exact diffContOnCl_of_analyticOnNhd_disk
      ((hactual u (sphere_subset_closedBall hu)).sub (hm u (sphere_subset_closedBall hu)))
  · apply diffContOnCl_of_analyticOnNhd_disk
    intro u hu
    exact ((hactual' u hu).sub (hm' u hu)).congr (hinner u hu).symm

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.norm_pairRatioError_le_of_cauchy'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.norm_pairRatioError_le_of_cauchy
