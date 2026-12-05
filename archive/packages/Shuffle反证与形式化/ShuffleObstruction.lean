import Std

namespace ShuffleObstruction

abbrev Mat (R C : Type) := R → C → Prop

def step (u : R → R) (v : C → C) (P : Mat R C) : Mat R C :=
  fun i j => (∃ x, P x j ∧ u x=i) ∨ (∃ y,P i y ∧ v y=j)

def generates (T : Mat R C) (u : R → R) (v : C → C) :=
  ∃ P, step u v P=T

def run (S : Mat R C) : List ((R → R) × (C → C)) → Mat R C
  | [] => S
  | (u,v)::w => step u v (run S w)

theorem identityStep (S : Mat R C) : step id id S=S := by
  funext i j; apply propext
  constructor
  · rintro (⟨x,h,e⟩|⟨y,h,e⟩)
    · change x=i at e; exact e ▸ h
    · change y=j at e; exact e ▸ h
  · intro h; exact Or.inl ⟨i,h,rfl⟩

theorem lastLetter (S : Mat R C) (w) (ne : run S w≠S) :
    ∃ u v,(u≠id ∨ v≠id) ∧ generates (run S w) u v := by
  classical
  induction w with
  | nil => exact False.elim (ne rfl)
  | cons a w ih =>
    obtain ⟨u,v⟩ := a
    by_cases e : u=id ∧ v=id
    · obtain ⟨rfl,rfl⟩ := e
      simpa only [run,identityStep] using ih (by simpa only [run,identityStep] using ne)
    · exact ⟨u,v,by grind,_,rfl⟩

def safe (u : R → R) (v : C → C) (T : Mat R C) : Mat R C :=
  fun i j => T (u i) j ∧ T i (v j)

def companion (T : Mat R C) (u : R → R) (v : C → C) :=
  ∀ i j,T i j → ((∃ x,u x=i ∧ T x (v j)) ∨ (∃ y,v y=j ∧ T (u i) y))

theorem companionIff (T : Mat R C) (u : R → R) (v : C → C) :
    generates T u v ↔ companion T u v := by
  constructor
  · rintro ⟨P,eq⟩ i j h
    have he : step u v P i j := eq.symm ▸ h
    rcases he with ⟨x,hx,ex⟩|⟨y,hy,ey⟩
    · exact Or.inl ⟨x,ex,eq ▸ Or.inr ⟨j,hx,rfl⟩⟩
    · exact Or.inr ⟨y,ey,eq ▸ Or.inl ⟨i,hy,rfl⟩⟩
  · intro h
    refine ⟨safe u v T,?_⟩
    funext i j; apply propext; constructor
    · rintro (⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)
      · exact hx.1
      · exact hy.2
    · intro ht
      rcases h i j ht with ⟨x,ex,hx⟩|⟨y,ey,hy⟩
      · exact Or.inl ⟨x,⟨ex.symm ▸ ht,hx⟩,ex⟩
      · exact Or.inr ⟨y,⟨hy,ey.symm ▸ ht⟩,ey⟩

theorem missingRow {T : Mat R C} (h : companion T u v) (i : R)
    (absent : ∀ x,u x≠i) (ht : T i j) : ∃ y,v y=j ∧ T (u i) y := by
  exact (h i j ht).elim (fun ⟨x,e,_⟩ => False.elim (absent x e)) id

theorem missingCol {T : Mat R C} (h : companion T u v) (j : C)
    (absent : ∀ y,v y≠j) (ht : T i j) : ∃ x,u x=i ∧ T x (v j) := by
  exact (h i j ht).elim id (fun ⟨y,e,_⟩ => False.elim (absent y e))

theorem smallMove {T : Mat R C} (h : companion T u v)
    (i a b : R) (j : C) (ea : u i=a) (eb : ∀ x,u x=i → x=b)
    (clean : v j=j ∧ ∀ y,v y=j → y=j) (hi : T i j) :
    T a j ∨ T b j := by
  rcases h i j hi with ⟨x,ex,hx⟩|⟨y,ey,hy⟩
  · exact Or.inr (by simpa only [eb x ex,clean.1] using hx)
  · exact Or.inl (by simpa only [ea,clean.2 y ey] using hy)

theorem tripleTest {T : Mat R C} (h : companion T u v)
    (ix : ∀ x,u x=i → x=a) (jy : ∀ y,v y=j → y=b) :
    ¬(T i j ∧ ¬T a (v j) ∧ ¬T (u i) b) := by
  rintro ⟨ht,hp,hq⟩
  rcases h i j ht with ⟨x,ex,hx⟩|⟨y,ey,hy⟩
  · exact hp (ix x ex ▸ hx)
  · exact hq (jy y ey ▸ hy)

end ShuffleObstruction
#print axioms ShuffleObstruction.lastLetter
#print axioms ShuffleObstruction.companionIff
#print axioms ShuffleObstruction.missingRow
#print axioms ShuffleObstruction.smallMove
#print axioms ShuffleObstruction.tripleTest
