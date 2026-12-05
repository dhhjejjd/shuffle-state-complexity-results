import SafeCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace GlobalCover
open Finset SafeCuts
variable {C T : Type*} [Fintype C] [DecidableEq T]

-- One arc per source column. Targets can use the same arc.
theorem weighted_cover (Q : Finset T) (g : C → C) (E : C → C → Finset T)
    (w : T → ℕ) (budget : C → ℕ)
    (hit : ∀ t ∈ Q, ∃ b, t ∈ E b (g b))
    (price : ∀ b, ∑ t ∈ E b (g b), w t ≤ budget b) :
    (∑ t ∈ Q, w t) ≤ ∑ b, budget b := by
  classical
  let pick (t : T) (ht : t ∈ Q) := Classical.choose (hit t ht)
  let part (b : C) := Q.filter (fun t => ∃ h : t ∈ Q, pick t h = b)
  have sub (b : C) : part b ⊆ E b (g b) := by
    intro t ht
    obtain ⟨h,e⟩ := (mem_filter.mp ht).2
    exact e ▸ Classical.choose_spec (hit t h)
  have eq : univ.biUnion part = Q := by
    ext t
    constructor
    · intro h
      obtain ⟨_,_,hv⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hv).1
    · intro h
      exact mem_biUnion.mpr ⟨pick t h,mem_univ _,mem_filter.mpr ⟨h,h,rfl⟩⟩
  have dis : (↑(univ : Finset C) : Set C).PairwiseDisjoint part := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro t ha hb
    obtain ⟨_,e⟩ := (mem_filter.mp ha).2
    obtain ⟨_,p⟩ := (mem_filter.mp hb).2
    exact ne (e.symm.trans p)
  calc
    (∑ t ∈ Q, w t) = ∑ b, ∑ t ∈ part b, w t := by
      conv_lhs => rw [← eq]
      exact sum_biUnion dis
    _ ≤ ∑ b, budget b := sum_le_sum (fun b _ =>
      (sum_le_sum_of_subset (sub b)).trans (price b))

-- Missing target column forces transport by the row function alone.
theorem missing_transport {R : Type*} [DecidableEq R] [DecidableEq C]
    (f : R → R) (g : C → C) (P K : R → Finset C) (col : C → Finset R)
    (types : ∀ j i, i ∈ col j ↔ j ∈ K i)
    (letter : ∀ i j, j ∈ K i ↔ Step f g P i j)
    (j : C) (miss : ∀ b, g b ≠ j) : col j ⊆ (col (g j)).image f := by
  intro i h
  rcases (column_star f g K).1 ⟨P,letter⟩ i j ((types j i).1 h) with ⟨a,e,v⟩|⟨b,e,_⟩
  · exact mem_image.mpr ⟨a,(types _ _).2 v,e⟩
  · exact False.elim (miss b e)

#print axioms weighted_cover
#print axioms missing_transport
end GlobalCover
