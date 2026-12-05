import Std
namespace FiberBoundary

def Step {R C : Type} (f : R → R) (g : C → C) (P : R → C → Prop) (i : R) (j : C) :=
  (∃ a, P a j ∧ f a = i) ∨ (∃ b, P i b ∧ g b = j)

def Miss {T : Type} (f : T → T) (a : T) := ∀ x, f x ≠ a
def Band {T : Type} (f : T → T) (a : T) :=
  Miss f a ∨ ∃ b, Miss f b ∧ f b = a

def Boundary {R C : Type} (K : R → C → Prop) (f : R → R) (g : C → C) (a : R) (b : C) :=
  (Miss f a ∧ K (f a) b) ∨ (Miss g b ∧ K a (g b))

theorem boundary_exact {R C : Type} (K : R → C → Prop) (f : R → R) (g : C → C)
    (rows : ∀ a, Miss f a → ∀ j, K a j ↔ ∃ b, K (f a) b ∧ g b = j)
    (cols : ∀ b, Miss g b → ∀ i, K i b ↔ ∃ a, K a (g b) ∧ f a = i)
    (i : R) (j : C) :
    Step f g (Boundary K f g) i j ↔ K i j ∧ (Band f i ∨ Band g j) := by
  constructor
  · rintro (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
    · rcases ha with ⟨m,h⟩|⟨m,h⟩
      · exact ⟨h,Or.inl (Or.inr ⟨a,m,rfl⟩)⟩
      · exact ⟨(cols _ m _).2 ⟨a,h,rfl⟩,Or.inr (Or.inl m)⟩
    · rcases hb with ⟨m,h⟩|⟨m,h⟩
      · exact ⟨(rows _ m _).2 ⟨b,h,rfl⟩,Or.inl (Or.inl m)⟩
      · exact ⟨h,Or.inr (Or.inr ⟨b,m,rfl⟩)⟩
  · rintro ⟨h,(m|⟨a,m,rfl⟩)|(m|⟨b,m,rfl⟩)⟩
    · obtain ⟨b,hb,e⟩ := (rows _ m _).1 h
      exact Or.inr ⟨b,Or.inl ⟨m,hb⟩,e⟩
    · exact Or.inl ⟨a,Or.inl ⟨m,h⟩,rfl⟩
    · obtain ⟨a,ha,e⟩ := (cols _ m _).1 h
      exact Or.inl ⟨a,Or.inr ⟨m,ha⟩,e⟩
    · exact Or.inr ⟨b,Or.inr ⟨m,h⟩,rfl⟩

theorem exact_completion {R C : Type} (K : R → C → Prop) (f : R → R) (g : C → C)
    (rows : ∀ a, Miss f a → ∀ j, K a j ↔ ∃ b, K (f a) b ∧ g b = j)
    (cols : ∀ b, Miss g b → ∀ i, K i b ↔ ∃ a, K a (g b) ∧ f a = i) :
    (∃ P, ∀ i j, Step f g P i j ↔ K i j) ↔
    ∀ i j, K i j → ¬ Band f i → ¬ Band g j →
      (∃ a, f a = i ∧ K a (g j)) ∨ (∃ b, g b = j ∧ K (f i) b) := by
  classical
  constructor
  · rintro ⟨P,eq⟩ i j h _ _
    rcases (eq i j).2 h with ⟨a,ha,e⟩|⟨b,hb,e⟩
    · exact Or.inl ⟨a,e,(eq _ _).1 (Or.inr ⟨j,ha,rfl⟩)⟩
    · exact Or.inr ⟨b,e,(eq _ _).1 (Or.inl ⟨i,hb,rfl⟩)⟩
  · intro residual
    let safe := fun a b => K (f a) b ∧ K a (g b)
    refine ⟨safe,fun i j => ⟨?_,?_⟩⟩
    · rintro (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
      · exact ha.1
      · exact hb.2
    · intro h
      by_cases covered : Band f i ∨ Band g j
      · have hb := (boundary_exact K f g rows cols i j).2 ⟨h,covered⟩
        have inc : ∀ a b, Boundary K f g a b → safe a b := by
          intro a b x
          rcases x with ⟨m,p⟩|⟨m,p⟩
          · exact ⟨p,(rows _ m _).2 ⟨b,p,rfl⟩⟩
          · exact ⟨(cols _ m _).2 ⟨a,p,rfl⟩,p⟩
        rcases hb with ⟨a,p,e⟩|⟨b,p,e⟩
        · exact Or.inl ⟨a,inc _ _ p,e⟩
        · exact Or.inr ⟨b,inc _ _ p,e⟩
      · rcases residual i j h (fun m => covered (Or.inl m)) (fun m => covered (Or.inr m)) with
          ⟨a,e,p⟩|⟨b,e,p⟩
        · exact Or.inl ⟨a,⟨e.symm ▸ h,p⟩,e⟩
        · exact Or.inr ⟨b,⟨p,e.symm ▸ h⟩,e⟩
#print axioms boundary_exact
#print axioms exact_completion
end FiberBoundary
