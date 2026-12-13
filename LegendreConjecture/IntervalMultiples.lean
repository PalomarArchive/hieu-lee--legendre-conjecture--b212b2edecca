module

public import Mathlib.Data.Nat.Factorization.Basic

public section

namespace LegendreConjecture

open Finset

/-- The number of multiples of `d` in `(A, B]` is the difference of the two quotients. -/
theorem multiples_in_interval {A B : ℕ} (h : A ≤ B) (d : ℕ) :
    (#{m ∈ Ioc A B | d ∣ m} : ℤ) = (↑(B / d) : ℤ) - ↑(A / d) := by
  have hs := Ioc_union_Ioc_eq_Ioc (Nat.zero_le A) h
  have hdis := Ioc_disjoint_Ioc_of_le (a := 0) (d := B) (le_refl A)
  have heq := congrArg (fun s : Finset ℕ ↦ (s.filter (d ∣ ·)).card) hs
  have hd' := hdis.mono (filter_subset (d ∣ ·) _) (filter_subset (d ∣ ·) _)
  simp only [filter_union, card_union_of_disjoint hd', Nat.Ioc_filter_dvd_card_eq_div] at heq
  omega

end LegendreConjecture
