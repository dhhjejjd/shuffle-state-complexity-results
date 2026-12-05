import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
namespace FiberGluing
variable {C I : Type*} [DecidableEq C]

theorem pair_union (g : C → C) (A B : Finset C)
    (a : (A.image g).card = A.card) (b : (B.image g).card = B.card)
    (p : ((A.image g) ∩ (B.image g)).card = (A ∩ B).card) :
    Set.InjOn g (↑(A ∪ B) : Set C) := by
  apply Finset.card_image_iff.mp
  rw [Finset.image_union]
  have h := Finset.card_union_add_card_inter (A.image g) (B.image g)
  have k := Finset.card_union_add_card_inter A B
  omega

theorem common_permutation (g : C → C) (H : Finset I) (A : I → Finset C)
    (localCard : ∀ i ∈ H, ((A i).image g).card = (A i).card)
    (pairCard : ∀ i ∈ H, ∀ j ∈ H,
      (((A i).image g) ∩ ((A j).image g)).card = ((A i) ∩ (A j)).card) :
    ∃ π : Equiv.Perm C, ∀ i ∈ H, ∀ x ∈ A i, π x = g x := by
  classical
  let U := H.biUnion A
  have inj : Set.InjOn g (↑U : Set C) := by
    intro x hx y hy eq
    obtain ⟨i,hi,xi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,yj⟩ := Finset.mem_biUnion.mp hy
    exact pair_union g _ _ (localCard i hi) (localCard j hj) (pairCard i hi j hj)
      (Finset.mem_union_left _ xi) (Finset.mem_union_right _ yj) eq
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (fun x : U => (x : C))
    (fun x : U => g x) Subtype.val_injective (fun x y h => Subtype.ext (inj x.property y.property h))
  exact ⟨π, fun i hi x hx => hπ ⟨x,Finset.mem_biUnion.mpr ⟨i,hi,hx⟩⟩⟩

theorem fiber_disjoint (g : C → C) (A : I → Finset C) (H : Finset I)
    (localCard : ∀ i ∈ H, ((A i).image g).card = (A i).card)
    {x y : C} (ne : x ≠ y) (eq : g x = g y) :
    ∀ i ∈ H, x ∈ A i → y ∉ A i := by
  intro i hi hx hy
  exact ne ((Finset.card_image_iff.mp (localCard i hi)) hx hy eq)

-- Each fiber contributes exactly the target bit; the trace sum is coordinatewise.
theorem trace_coordinate (g : C → C) (S : Finset C) (b : C)
    (localCard : (S.image g).card = S.card) :
    (S.filter (fun c => g c = b)).card = if b ∈ S.image g then 1 else 0 := by
  classical
  have inj := Finset.card_image_iff.mp localCard
  by_cases hit : b ∈ S.image g
  · obtain ⟨c,hc,ec⟩ := Finset.mem_image.mp hit
    have eq : S.filter (fun a => g a = b) = {c} := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨fun h => inj h.1 hc (h.2.trans ec.symm), fun e => e.symm ▸ ⟨hc,ec⟩⟩
    simp [eq,hit]
  · have eq : S.filter (fun a => g a = b) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a h
      obtain ⟨ha,ea⟩ := Finset.mem_filter.mp h
      exact hit (Finset.mem_image.mpr ⟨a,ha,ea⟩)
    simp [eq,hit]

#print axioms trace_coordinate
#print axioms common_permutation
#print axioms fiber_disjoint
end FiberGluing
