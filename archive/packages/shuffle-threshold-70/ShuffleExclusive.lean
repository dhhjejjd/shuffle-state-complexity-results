import Std

namespace ShuffleExclusive

def Step {R C : Type} (u : R → R) (v : C → C) (P : R → C → Prop) (i : R) (j : C) : Prop :=
  (∃ a, P a j ∧ u a = i) ∨ (∃ b, P i b ∧ v b = j)

-- The full fiber is contained in the missing labels, as happens for
-- every element of im(u) outside im(u²), and likewise on columns.
theorem fiber_or {R C : Type} (u : R → R) (v : C → C) (P : R → C → Prop)
    (x : R) (y : C) (hx : ∀ a, u a = x → ∀ i, u i ≠ a)
    (hy : ∀ b, v b = y → ∀ j, v j ≠ b) :
    (∃ b, v b = y ∧ Step u v P x b) ↔
    (∃ a, u a = x ∧ Step u v P a y) := by
  constructor
  · rintro ⟨b,hb,h⟩
    rcases h with ⟨a,hp,ha⟩ | ⟨j,_,hj⟩
    · exact ⟨a,ha,Or.inr ⟨b,hp,hb⟩⟩
    · exact False.elim (hy b hb j hj)
  · rintro ⟨a,ha,h⟩
    rcases h with ⟨i,_,hi⟩ | ⟨b,hp,hb⟩
    · exact False.elim (hx a ha i hi)
    · exact ⟨b,hb,Or.inl ⟨a,hp,ha⟩⟩

theorem exclusive_of_second_image {X : Type} (f : X → X) (x : X)
    (h : ∀ j, f (f j) ≠ x) (a : X) (ha : f a = x) (i : X) : f i ≠ a := by
  intro eq
  exact h i ((congrArg f eq).trans ha)

def Companion {R C : Type} (u : R → R) (v : C → C) (i : R) (j : C)
    (r : R) (c : C) : Prop :=
    (u r = i ∧ c = v j) ∨ (r = u i ∧ v c = j)

theorem upper_invisible {R C : Type} (u : R → R) (v : C → C) (i x : R) (j b : C)
    (hi : ∃ a, u a = i) (hx : ∀ a, u (u a) ≠ x) (hb : ∀ a, v a ≠ b) :
    ¬ Companion u v i j x b := by
  rintro (⟨_,h⟩ | ⟨h,_⟩)
  · exact hb j h.symm
  · obtain ⟨a,ha⟩ := hi
    exact hx a ((congrArg u ha).trans h.symm)

theorem lower_invisible {R C : Type} (u : R → R) (v : C → C) (i a : R) (j y : C)
    (hj : ∃ b, v b = j) (hy : ∀ b, v (v b) ≠ y) (ha : ∀ b, u b ≠ a) :
    ¬ Companion u v i j a y := by
  rintro (⟨_,h⟩ | ⟨h,_⟩)
  · obtain ⟨b,hb⟩ := hj
    exact hy b ((congrArg v hb).trans h.symm)
  · exact ha i h.symm

#print axioms upper_invisible
#print axioms lower_invisible
#print axioms fiber_or
#print axioms exclusive_of_second_image
end ShuffleExclusive
