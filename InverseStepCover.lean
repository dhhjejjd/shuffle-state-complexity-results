import Mathlib.Tactic
namespace InverseStepCover

variable {A B : Type*}
def Step (f : A → A) (g : B → B) (P : A → B → Prop) (i : A) (j : B) : Prop :=
  (∃ a, f a = i ∧ P a j) ∨ (∃ b, g b = j ∧ P i b)

def Safe (f : A → A) (g : B → B) (Q : A → B → Prop) (i : A) (j : B) : Prop :=
  Q (f i) j ∧ Q i (g j)

theorem exact_cover (f : A → A) (g : B → B) (Q : A → B → Prop) :
    (∃ P, ∀ i j, Q i j ↔ Step f g P i j) ↔
      ∀ i j, Q i j → Step f g (Safe f g Q) i j := by
  constructor
  · rintro ⟨P,hP⟩
    have hs (i j) (h : P i j) : Safe f g Q i j :=
      ⟨(hP _ _).mpr (Or.inl ⟨i,rfl,h⟩), (hP _ _).mpr (Or.inr ⟨j,rfl,h⟩)⟩
    intro i j h
    rcases (hP _ _).mp h with ⟨a,e,ha⟩ | ⟨b,e,hb⟩
    · exact Or.inl ⟨a,e,hs _ _ ha⟩
    · exact Or.inr ⟨b,e,hs _ _ hb⟩
  · intro h
    refine ⟨Safe f g Q, fun i j => ⟨h _ _, ?_⟩⟩
    rintro (⟨a,rfl,ha⟩ | ⟨b,rfl,hb⟩)
    · exact ha.1
    · exact hb.2

variable [DecidableEq B]
/-- Even without global surjectivity, demanded columns consume distinct
    sources. R can encode the union of all eligible witness choices. -/
theorem hall_obstruction (g : B → B) (F U : Finset B)
    (h : ∀ j ∈ F, ∃ b ∈ U, g b = j) :
    F.card ≤ U.card := by
  have hsub : F ⊆ U.image g := by
    intro j hj
    obtain ⟨b, hb, e⟩ := h j hj
    exact Finset.mem_image.mpr ⟨b,hb,e⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end InverseStepCover
#print axioms InverseStepCover.exact_cover
#print axioms InverseStepCover.hall_obstruction
