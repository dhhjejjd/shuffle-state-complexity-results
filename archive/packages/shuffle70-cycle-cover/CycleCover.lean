import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace CycleCover
open Finset
def prune {C : Type*} (E : C → C → Prop) (win : C → C → C → Prop) (a b : C) :=
  (∃ k, E a b ∧ E b k ∧ win a b k) ∧ (∃ p, E p a ∧ E a b ∧ win p a b)
theorem survive {C : Type*} (g : C → C) (onto : Function.Surjective g)
    (E : C → C → Prop) (win : C → C → C → Prop)
    (e : ∀ b, E b (g b)) (w : ∀ b, win b (g b) (g (g b))) :
    ∀ b, prune E win b (g b) := by
  intro b
  obtain ⟨p,rfl⟩ := onto b
  exact ⟨⟨_,e _,e _,w _⟩,⟨p,e _,e _,w _⟩⟩

-- Scale the fractional certificate to integers. x picks amounts of arcs;
-- A records incidence of an arc with a target.
theorem scaled_bound {T B C : Type*} [Fintype T] [Fintype B] [Fintype C]
    (D : ℕ) (x : B → C → ℕ) (A : T → B → C → ℕ) (w : T → ℕ) (M : B → ℕ)
    (mass : ∀ b, ∑ c, x b c = D)
    (cover : ∀ t, D ≤ ∑ b, ∑ c, x b c * A t b c)
    (cap : ∀ b c, ∑ t, w t * A t b c ≤ M b) :
    D * (∑ t, w t) ≤ D * ∑ b, M b := by
  classical
  calc
    D * (∑ t, w t) = ∑ t, w t * D := by rw [Nat.mul_comm, sum_mul]
    _ ≤ ∑ t, w t * (∑ b, ∑ c, x b c * A t b c) :=
      sum_le_sum (fun t _ => Nat.mul_le_mul_left _ (cover t))
    _ = ∑ b, ∑ c, x b c * (∑ t, w t * A t b c) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
      simp only [Nat.mul_left_comm]
    _ ≤ ∑ b, ∑ c, x b c * M b := sum_le_sum (fun b _ =>
      sum_le_sum (fun c _ => Nat.mul_le_mul_left _ (cap b c)))
    _ = D * ∑ b, M b := by simp only [← sum_mul,mass,mul_sum]
#print axioms survive
#print axioms scaled_bound
end CycleCover
