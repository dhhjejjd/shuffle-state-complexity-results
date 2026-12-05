import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

namespace SafeCuts
open Finset
variable {R C I : Type*} [DecidableEq C]

def Step (f : R → R) (g : C → C) (P : R → Finset C) (i : R) (j : C) :=
  (∃ a, j ∈ P a ∧ f a = i) ∨ (∃ b, b ∈ P i ∧ g b = j)

theorem column_star (f : R → R) (g : C → C) (K : R → Finset C) :
    (∃ P, ∀ i j, j ∈ K i ↔ Step f g P i j) ↔
    ∀ i j, j ∈ K i →
      (∃ a, f a = i ∧ g j ∈ K a) ∨ (∃ b, g b = j ∧ b ∈ K (f i)) := by
  classical
  constructor
  · rintro ⟨P,h⟩ i j hj
    rcases (h i j).1 hj with ⟨a,p,e⟩|⟨b,p,e⟩
    · exact Or.inl ⟨a,e,(h _ _).2 (Or.inr ⟨j,p,rfl⟩)⟩
    · exact Or.inr ⟨b,e,(h _ _).2 (Or.inl ⟨i,p,rfl⟩)⟩
  · intro h
    refine ⟨fun i => (K (f i)).filter (fun j => g j ∈ K i),fun i j => ⟨?_,?_⟩⟩
    · intro p
      rcases h i j p with ⟨a,e,v⟩|⟨b,e,v⟩
      · exact Or.inl ⟨a,mem_filter.mpr ⟨e.symm ▸ p,v⟩,e⟩
      · exact Or.inr ⟨b,mem_filter.mpr ⟨v,e.symm ▸ p⟩,e⟩
    · rintro (⟨a,v,rfl⟩|⟨b,v,rfl⟩)
      · exact (mem_filter.mp v).1
      · exact (mem_filter.mp v).2

theorem intersecting_trace_cut (g : C → C) (A : C → I → Prop) (Q W : Finset C)
    (localInj : ∀ c d i, A c i → A d i → g c = g d → c = d)
    (crossing : ∀ c ∈ Q, ∀ d ∈ Q, c ≠ d → ∃ i, A c i ∧ A d i)
    (fit : ∀ c ∈ Q, g c ∈ W) : Q.card ≤ W.card := by
  have h : Set.InjOn g (Q : Set C) := by
    intro c hc d hd eq
    by_contra ne
    obtain ⟨i,a,b⟩ := crossing c hc d hd ne
    exact ne (localInj c d i a b eq)
  calc Q.card = (Q.image g).card := (card_image_iff.mpr h).symm
       _ ≤ W.card := card_le_card (image_subset_iff.mpr fit)

-- Two slots per center: an outgoing column hit or an incoming column hit.
theorem two_sided_cut (g : C → C) (Q A B : Finset C) (inj : Function.Injective g)
    (cover : ∀ j ∈ Q, g j ∈ A ∨ ∃ b ∈ B, g b = j) :
    Q.card ≤ A.card + B.card := by
  classical
  let V := Q.filter (fun j => g j ∈ A)
  have hv : (V.image g) ⊆ A := image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2)
  have hw : Q \ V ⊆ B.image g := by
    intro j hj
    obtain ⟨q,no⟩ := mem_sdiff.mp hj
    rcases cover j q with p|⟨b,p,e⟩
    · exact False.elim (no (mem_filter.mpr ⟨q,p⟩))
    · exact mem_image.mpr ⟨b,p,e⟩
  have h₁ : V.card ≤ A.card := (card_image_of_injective V inj) ▸ card_le_card hv
  have h₂ := (card_le_card hw).trans (card_image_le : (B.image g).card ≤ B.card)
  have h₃ := card_sdiff_add_card_eq_card (filter_subset (fun j => g j ∈ A) Q)
  change (Q \ V).card + V.card = Q.card at h₃
  omega

theorem anchor_rel (f : R → R) (g : C → C) (P K : R → Finset C) (h : R)
    (exactK : ∀ i j, j ∈ K i ↔ Step f g P i j)
    (miss : ∀ a, f a ≠ h) (deg : (K h).card = (K (f h)).card)
    (inj : Function.Injective g) (j : C) : j ∈ K (f h) ↔ g j ∈ K h := by
  have sub : P h ⊆ K (f h) := fun b v => (exactK _ _).2 (Or.inl ⟨h,v,rfl⟩)
  have img : (P h).image g = K h := by
    ext b
    constructor
    · intro v
      obtain ⟨c,w,e⟩ := mem_image.mp v
      exact (exactK _ _).2 (Or.inr ⟨c,w,e⟩)
    · intro v
      rcases (exactK _ _).1 v with ⟨a,_,e⟩|⟨a,p,e⟩
      · exact False.elim (miss a e)
      · exact mem_image.mpr ⟨a,p,e⟩
  have cardEq : (P h).card = (K (f h)).card := by
    rw [← deg,← img,card_image_of_injective _ inj]
  have same := eq_of_subset_of_card_le sub cardEq.ge
  rw [← same,← img]
  exact ⟨fun p => mem_image.mpr ⟨j,p,rfl⟩,fun p => by
    obtain ⟨b,v,e⟩ := mem_image.mp p
    exact inj e ▸ v⟩

end SafeCuts
