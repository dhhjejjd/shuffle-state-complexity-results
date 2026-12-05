import SafeCuts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SafeCuts
open Finset
variable {R C : Type*} [DecidableEq C]

-- A hole between the two permutation neighbors certifies a dirty row of f.
theorem dirty_window (f : R → R) (g : C ≃ C) (K : R → Finset C)
    (letter : ∃ P, ∀ i j, j ∈ K i ↔ Step f g P i j)
    {i : R} {j : C} (p : j ∈ K i) (nxt : g j ∉ K i) (prv : g.symm j ∉ K i) :
    ¬ (f i = i ∧ ∀ a, f a = i → a = i) := by
  rintro ⟨fix,unique⟩
  rcases (column_star f g K).1 letter i j p with ⟨a,h,v⟩|⟨b,h,v⟩
  · exact nxt (unique a h ▸ v)
  · have eq : b = g.symm j := by rw [← h]; simp
    exact prv (eq ▸ fix ▸ v)

-- W(q) consists of forced dirty labels; t(q) is a checkable lower bound
-- valid for each choice of the two neighbors. Charges on a label have a cap.
theorem charge_bound {J : Type*} [DecidableEq J]
    (D : Finset R) (Q : Finset J) (W : J → Finset R)
    (w : R → J → ℕ) (t : J → ℕ) (cap : ℕ)
    (forced : ∀ j ∈ Q, W j ⊆ D)
    (lower : ∀ j ∈ Q, t j ≤ ∑ i ∈ W j, w i j)
    (budget : ∀ i ∈ D, ∑ j ∈ Q, w i j ≤ cap) :
    (∑ j ∈ Q, t j) ≤ D.card * cap := by
  calc
    (∑ j ∈ Q, t j) ≤ ∑ j ∈ Q, ∑ i ∈ D, w i j := by
      apply sum_le_sum
      intro j hj
      exact (lower j hj).trans (sum_le_sum_of_subset (forced j hj))
    _ = ∑ i ∈ D, ∑ j ∈ Q, w i j := sum_comm
    _ ≤ ∑ _i ∈ D, cap := sum_le_sum budget
    _ = D.card * cap := by simp

#print axioms dirty_window
#print axioms charge_bound

theorem mismatch_budget [DecidableEq R] (f : R → R) (g : C → C) (K : R → Finset C)
    (σ : R ≃ R) (B D : Finset R) (changes : ∀ r, f r ≠ σ r → r ∈ D)
    (letter : ∃ P, ∀ i j, j ∈ K i ↔ Step f g P i j)
    (holes : ∀ i ∈ B, ∃ j ∈ K i, g j ∉ K (σ.symm i) ∧
      ∀ b, g b = j → b ∉ K (σ i)) : B.card ≤ 2 * D.card := by
  classical
  have sub : B ⊆ D ∪ D.image f := by
    intro i hi
    obtain ⟨j,hj,out,inc⟩ := holes i hi
    rcases (column_star f g K).1 letter i j hj with ⟨a,e,w⟩|⟨b,e,w⟩
    · apply mem_union_right
      refine mem_image.mpr ⟨a,changes a ?_,e⟩
      intro h
      have ha : σ.symm i = a := by rw [← e,h]; simp
      exact out (ha.symm ▸ w)
    · apply mem_union_left
      apply changes
      intro h
      exact inc b e (h ▸ w)
  have h₁ := card_le_card sub
  have h₂ := card_union_le D (D.image f)
  have h₃ : (D.image f).card ≤ D.card := card_image_le
  omega

#print axioms mismatch_budget

theorem dirty_image_bound [DecidableEq R] (f : R → R) (D M : Finset R)
    (moved : ∀ a, f a ≠ a → a ∈ M)
    (hit : ∀ i ∈ D, ∃ a, f a = i)
    (dirty : ∀ i ∈ D, ¬ (f i = i ∧ ∀ a, f a = i → a = i)) :
    D.card ≤ M.card := by
  classical
  suffices sub : D ⊆ M.image f from (card_le_card sub).trans card_image_le
  intro i hi
  by_contra no
  have uniq : ∀ a, f a = i → a = i := by
    intro a e
    by_contra ne
    exact no (mem_image.mpr ⟨a,moved a (fun fix => ne (fix.symm.trans e)),e⟩)
  obtain ⟨a,e⟩ := hit i hi
  exact dirty i hi ⟨uniq a e ▸ e,uniq⟩

#print axioms dirty_image_bound

-- A short permutation cycle contributes at least one unit of price per label.
-- Cycles are disjoint, so the same price is never charged twice.
theorem short_cycle_price {L : Type*} [DecidableEq L] (cycles : Finset (Finset L))
    (labels : Finset L) (price : L → ℕ) (unit : ℕ)
    (separate : (↑cycles : Set (Finset L)).PairwiseDisjoint id)
    (inside : cycles.biUnion id ⊆ labels)
    (priced : ∀ S ∈ cycles, S.card * unit ≤ ∑ i ∈ S, price i) :
    (cycles.biUnion id).card * unit ≤ ∑ i ∈ labels, price i := by
  calc
    (cycles.biUnion id).card * unit = ∑ S ∈ cycles, S.card * unit := by
      rw [card_biUnion separate, sum_mul]
      rfl
    _ ≤ ∑ S ∈ cycles, ∑ i ∈ S, price i := sum_le_sum priced
    _ = ∑ i ∈ cycles.biUnion id, price i := (sum_biUnion separate).symm
    _ ≤ ∑ i ∈ labels, price i := sum_le_sum_of_subset inside

#print axioms short_cycle_price
end SafeCuts
