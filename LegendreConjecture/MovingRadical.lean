module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin

/-! Passing from ordered gaps to three indexed shifts. -/

public section

namespace LegendreConjecture.RowGeometry

/-- The moving binary forms input for `Y ∏ i, (X + d i * Y)` at `Y = 1` and
`ε = 1/4`, with `C` measuring the loss in the shift bound. -/
@[expose] def MovingRadicalHypothesis (C : ℕ) : Prop :=
  ∀ (N K : ℕ) (d : Fin 3 → ℕ), 1 ≤ N → 3 ≤ K → Function.Injective d →
    (∀ i, d i ≤ K) →
    N ^ 7 ≤ (K + 1) ^ C * (∏ i, (N + d i)).primeFactors.prod id ^ 4

theorem movingRadical_of_ordered {C : ℕ}
    (h : ∀ x p q K : ℕ, 0 < x → 0 < p → 0 < q → 3 ≤ K → p + q ≤ K →
      x ^ 7 ≤ (K + 1) ^ C * (x * (x + p) * (x + (p + q))).primeFactors.prod id ^ 4) :
    MovingRadicalHypothesis C := by
  intro N K d hN hK hd hdK
  let e := Tuple.sort d
  have hs : StrictMono (d ∘ e) := (Tuple.monotone_sort d).strictMono_of_injective
    (hd.comp e.injective)
  have h01 : d (e 0) < d (e 1) := hs (by decide : (0 : Fin 3) < 1)
  have h12 : d (e 1) < d (e 2) := hs (by decide : (1 : Fin 3) < 2)
  let x := N + d (e 0)
  let p := d (e 1) - d (e 0)
  let q := d (e 2) - d (e 1)
  have hk := hdK (e 2)
  have hp : 0 < p := Nat.sub_pos_of_lt h01
  have hq : 0 < q := Nat.sub_pos_of_lt h12
  have hsum : p + q ≤ K := by unfold p q; omega
  have he := Equiv.prod_comp e (fun i ↦ N + d i)
  rw [Fin.prod_univ_three] at he
  rw [← he]
  have h₁ : N + d (e 1) = x + p := by unfold x p; omega
  have h₂ : N + d (e 2) = x + (p + q) := by unfold x p q; omega
  rw [h₁, h₂]
  exact (Nat.pow_le_pow_left (Nat.le_add_right N _) 7).trans
    (h x p q K (by unfold x; omega) hp hq hK hsum)

end LegendreConjecture.RowGeometry
