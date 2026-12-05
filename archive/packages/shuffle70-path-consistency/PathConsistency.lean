import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace PathConsistency
open Finset
-- A permitted triple collects a price at its center. Actual permutations
-- telescope the edge potential, even when they have many disjoint cycles.
theorem cycle_price {C : Type*} [Fintype C] (g : Equiv.Perm C)
    (w : C → ℤ) (P : C → C → ℤ)
    (localBound : ∀ b, w (g b) ≤ P (g b) (g (g b)) - P b (g b)) :
    ∑ j, w j ≤ 0 := by
  have bound := sum_le_sum (s := (univ : Finset C)) (fun b _ => localBound b)
  rw [sum_sub_distrib] at bound
  have eq := Equiv.sum_comp g (fun b => P b (g b))
  change (∑ b, P (g b) (g (g b))) = ∑ b, P b (g b) at eq
  rw [eq,sub_self,Equiv.sum_comp g w] at bound
  exact bound

-- Selecting exactly one triple per center leaves two label functions.
-- Equality of incoming and outgoing edge indicators forces them to be inverses.
theorem glue {C : Type*} (prev next : C → C)
    (balance : ∀ i j, next i = j ↔ prev j = i) :
    ∃ g : Equiv.Perm C, (∀ j, g j = next j) ∧ ∀ j, g.symm j = prev j := by
  exact ⟨⟨next,prev,fun i => (balance i _).1 rfl,fun j => (balance _ j).2 rfl⟩,
    fun _ => rfl,fun _ => rfl⟩
#print axioms cycle_price
#print axioms glue
end PathConsistency
