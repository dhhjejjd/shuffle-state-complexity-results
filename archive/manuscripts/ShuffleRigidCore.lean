import Std
namespace ShuffleRigidCore

abbrev Mat (R C : Type) := R → C → Prop
def step (f : R → R) (g : C → C) (P : Mat R C) : Mat R C :=
  fun i j => (∃ x,P x j ∧ f x=i) ∨ (∃ y,P i y ∧ g y=j)
def safe (f : R → R) (g : C → C) (K : Mat R C) : Mat R C :=
  fun i j => K (f i) j ∧ K i (g j)
def noLetter (K : Mat R C) :=
  ∀ f g,step f g (safe f g K)=K → f=id ∧ g=id

theorem maximal (K : Mat R C) (f : R → R) (g : C → C) :
    step f g (safe f g K)=K ↔ ∃ P, step f g P=K := by
  constructor
  · intro e; exact ⟨_,e⟩
  · rintro ⟨P,e⟩
    have sub (i j) (h : P i j) : safe f g K i j :=
      ⟨e ▸ Or.inl ⟨i,h,rfl⟩,e ▸ Or.inr ⟨j,h,rfl⟩⟩
    funext i j; apply propext; constructor
    · rintro (⟨x,h,rfl⟩|⟨y,h,rfl⟩)
      · exact h.1
      · exact h.2
    · intro ht; have hp : step f g P i j := e.symm ▸ ht
      rcases hp with ⟨x,h,eq⟩|⟨y,h,eq⟩
      · exact Or.inl ⟨x,sub x j h,eq⟩
      · exact Or.inr ⟨y,sub i y h,eq⟩

theorem antichains {K : Mat R C} (no : noLetter K) :
    (∀ i a,(∀ j,K i j → K a j) → i=a) ∧
    (∀ j b,(∀ i,K i j → K i b) → j=b) := by
  classical
  constructor
  · intro i a h
    let f (x : R) := if x=i then a else x
    have e : step f id K=K := by
      funext x j; apply propext; constructor
      · rintro (⟨v,hv,ev⟩|⟨y,hy,ey⟩)
        · by_cases vi : v=i
          · subst v; have ax : a=x := by simpa [f] using ev
            exact ax ▸ h j hv
          · have vx : v=x := by simpa [f,vi] using ev
            exact vx ▸ hv
        · change y=j at ey; exact ey ▸ hy
      · intro ht; exact Or.inr ⟨j,ht,rfl⟩
    have eq := congrFun (no f id ((maximal _ _ _).mpr ⟨K,e⟩)).1 i
    simpa [f] using eq.symm
  · intro j b h
    let g (y : C) := if y=j then b else y
    have e : step id g K=K := by
      funext i y; apply propext; constructor
      · rintro (⟨v,hv,ev⟩|⟨v,hv,ev⟩)
        · change v=i at ev; exact ev ▸ hv
        · by_cases vj : v=j
          · subst v; have by' : b=y := by simpa [g] using ev
            exact by' ▸ h i hv
          · have vy : v=y := by simpa [g,vj] using ev
            exact vy ▸ hv
      · intro ht; exact Or.inl ⟨i,ht,rfl⟩
    have eq := congrFun (no id g ((maximal _ _ _).mpr ⟨K,e⟩)).2 j
    simpa [g] using eq.symm

theorem asymmetric {K : Mat R C} (no : noLetter K)
    (u a : R → R) (v : C → C) (ua : ∀ i,u (a i)=i) (au : ∀ i,a (u i)=i)
    (pres : ∀ i j,K i j ↔ K (u i) (v j)) :
    u=id ∧ v=id := by
  let P : Mat R C := fun i j => K (a i) j
  have e : step a v P=K := by
    funext i j; apply propext; constructor
    · rintro (⟨x,h,rfl⟩|⟨y,h,rfl⟩)
      · exact h
      · simpa only [ua] using (pres (a i) y).mp h
    · intro ht; exact Or.inl ⟨u i,by simpa [P,au] using ht,au i⟩
  have eq := no a v ((maximal _ _ _).mpr ⟨P,e⟩)
  exact ⟨funext (fun i => by simpa only [eq.1,id_eq] using ua i),eq.2⟩

theorem oneAxis {K : Mat R C} (f a : R → R) (inv : ∀ i,a (f i)=i)
    (right : ∀ i,f (a i)=i) :
    step f id (safe f id K)=K ↔ ∀ i j,K i j → K (a i) j ∨ K (f i) j := by
  constructor
  · intro e i j ht
    have h : step f id (safe f id K) i j := e.symm ▸ ht
    rcases h with ⟨x,hx,rfl⟩|⟨y,hy,ey⟩
    · exact Or.inl (by rw [inv]; exact hx.2)
    · change y=j at ey; exact Or.inr (ey ▸ hy.1)
  · intro h; funext i j; apply propext; constructor
    · rintro (⟨x,hx,rfl⟩|⟨y,hy,ey⟩)
      · exact hx.1
      · change y=j at ey; exact ey ▸ hy.2
    · intro ht; rcases h i j ht with ha|hf
      · exact Or.inl ⟨a i,⟨by simpa only [right] using ht,ha⟩,right i⟩
      · exact Or.inr ⟨j,⟨hf,ht⟩,rfl⟩

end ShuffleRigidCore
#print axioms ShuffleRigidCore.maximal
#print axioms ShuffleRigidCore.antichains
#print axioms ShuffleRigidCore.asymmetric
#print axioms ShuffleRigidCore.oneAxis

