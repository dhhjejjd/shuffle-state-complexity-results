import Std
namespace ShuffleSecond

abbrev Mat (R C : Type) := R → C → Prop
def step (u : R → R) (v : C → C) (P : Mat R C) : Mat R C :=
  fun i j => (∃ x,P x j ∧ u x=i) ∨ (∃ y,P i y ∧ v y=j)
inductive Reach {R C : Type} (S : Mat R C) : Mat R C → Prop where
  | nil : Reach S S
  | snoc : Reach S P → (u : R → R) → (v : C → C) → Reach S (step u v P)
def cell (r : R) (c : C) : Mat R C := fun i j => i=r ∧ j=c

theorem compose (p : Reach A B) (q : Reach B C) : Reach A C := by
  induction q with
  | nil => exact p
  | snoc _ u v ih => exact ih.snoc u v

def swap [DecidableEq C] (c j x : C) := if x=c then j else if x=j then c else x
theorem invSwap [DecidableEq C] (c j x : C) : swap c j (swap c j x)=x := by
  by_cases h : c=j
  · subst j; by_cases e : x=c <;> simp [swap,e]
  · by_cases e : x=c
    · subst x; simp [swap,Ne.symm h]
    · by_cases k : x=j
      · subst x; simp [swap,Ne.symm h]
      · simp [swap,e,k]

def withRow (b : R) (P : Mat R C) : Mat R C := fun i j => i=b ∨ P i j

theorem copyWord [DecidableEq R] (b s a : R) (p : C → C) (hp : ∀ j,p (p j)=j)
    (P : Mat R C) :
    Reach (withRow b P)
      (withRow b (fun i j => P i j ∨ i=a ∧ (withRow b P) s (p j))) := by
  let f (i : R) := if i=s then a else b
  have eq : step (fun _ => b) p (step f p (withRow b P)) =
      withRow b (fun i j => P i j ∨ i=a ∧ (withRow b P) s (p j)) := by
    funext i j; apply propext; constructor
    · rintro (⟨_,_,rfl⟩|⟨y,(⟨x,hx,ef⟩|⟨z,hz,ez⟩),ey⟩)
      · exact Or.inl rfl
      · by_cases xs : x=s
        · subst x; have ea : a=i := by simpa [f] using ef
          exact Or.inr (Or.inr ⟨ea.symm,by simpa [← ey,hp] using hx⟩)
        · exact Or.inl (by simpa [f,xs] using ef.symm)
      · have ej : z=j := by rw [← ey,← ez,hp]
        subst z; exact hz.elim Or.inl (fun h => Or.inr (Or.inl h))
    · rintro (ib|h|⟨ia,h⟩)
      · exact Or.inr ⟨p j,Or.inr ⟨j,Or.inl ib,rfl⟩,hp j⟩
      · exact Or.inr ⟨p j,Or.inr ⟨j,Or.inr h,rfl⟩,hp j⟩
      · exact Or.inr ⟨p j,Or.inl ⟨s,h,by simp [f,ia]⟩,hp j⟩
  rw [← eq]; exact (Reach.nil.snoc f p).snoc _ _

theorem fullLine (r : R) (c : Fin n) :
    Reach (cell r c) (fun i (_ : Fin n) => i=r) := by
  let A (k : Nat) : Mat R (Fin n) := fun i j => i=r ∧ (j=c ∨ j.val<k)
  have aux (k : Nat) (le : k≤n) : Reach (cell r c) (A k) := by
    induction k with
    | zero => have eq : A 0=cell r c := by funext i j; simp [A,cell]
              rw [eq]; exact .nil
    | succ k ih =>
      let d : Fin n := ⟨k,by omega⟩
      have eq : step id (fun _ => d) (A k)=A (k+1) := by
        funext i j; apply propext; constructor
        · rintro (⟨x,⟨xr,h⟩,ex⟩|⟨y,⟨ir,_⟩,ey⟩)
          · change x=i at ex; exact ⟨ex.symm.trans xr,h.elim Or.inl (fun l => Or.inr (by omega))⟩
          · subst j; exact ⟨ir,Or.inr (Nat.lt_succ_self k)⟩
        · rintro ⟨ir,h⟩
          by_cases e : j.val=k
          · exact Or.inr ⟨c,⟨ir,Or.inl rfl⟩,Fin.ext e.symm⟩
          · exact Or.inl ⟨i,⟨ir,h.elim Or.inl (fun l => Or.inr (by omega))⟩,rfl⟩
      rw [← eq]; exact (ih (by omega)).snoc _ _
  have eq : A n = (fun i (_ : Fin n) => i=r) := by funext i j; simp [A,j.isLt]
  simpa only [eq] using aux n (Nat.le_refl n)

theorem startSeed (b r s : R) (c₀ c : Fin n) (choice : r=b ∨ r=s) :
    Reach (cell r c₀) (withRow b (cell s c)) := by
  have one := fullLine r c₀
  let U : Mat R (Fin n) := fun i _ => i=s ∨ i=r
  have first : step (fun _ => s) id (fun i (_ : Fin n) => i=r) = U := by
    funext i j; apply propext; constructor
    · rintro (⟨_,_,e⟩|⟨_,h,_⟩)
      · exact Or.inl e.symm
      · exact Or.inr h
    · rintro (is|ir)
      · exact Or.inl ⟨r,rfl,is.symm⟩
      · exact Or.inr ⟨j,ir,rfl⟩
  have second : step (fun _ => b) (fun _ => c) U=withRow b (cell s c) := by
    funext i j; apply propext; constructor
    · rintro (⟨_,_,e⟩|⟨_,is|ir,e⟩)
      · exact Or.inl e.symm
      · exact Or.inr ⟨is,e.symm⟩
      · exact choice.elim (fun h => Or.inl (ir.trans h)) (fun h => Or.inr ⟨ir.trans h,e.symm⟩)
    · rintro (ib|⟨is,jc⟩)
      · exact Or.inl ⟨s,Or.inl rfl,ib.symm⟩
      · exact Or.inr ⟨c,Or.inl is,jc.symm⟩
  rw [← second,← first]; exact (one.snoc _ _).snoc _ _

end ShuffleSecond

namespace ShuffleSecond

theorem fillExcept (T : Mat (Fin m) (Fin n)) (b s : Fin m) (c : Fin n)
    (ne : s≠b) :
    Reach (withRow b (cell s c))
      (withRow b (fun i j => cell s c i j ∨ i≠s ∧ T i j)) := by
  classical
  let A (l : List (Fin m × Fin n)) : Mat (Fin m) (Fin n) := fun i j =>
    cell s c i j ∨ i≠s ∧ T i j ∧ (i,j) ∈ l
  have aux (l) : Reach (withRow b (cell s c)) (withRow b (A l)) := by
    induction l with
    | nil =>
      have eq : A [] = cell s c := by funext i j; simp [A]
      rw [eq]; exact .nil
    | cons z l ih =>
      obtain ⟨a,j⟩ := z
      by_cases active : a≠s ∧ T a j
      · have corr := copyWord b s a (swap c j) (invSwap c j) (A l)
        have row (y) : withRow b (A l) s (swap c j y) ↔ y=j := by
          simp only [withRow,A,cell,ne,false_or,ne_eq,not_true_eq_false,
            false_and,or_false,true_and]
          constructor
          · intro h; rw [← invSwap c j y,h]; simp [swap]
          · rintro rfl; simp [swap]
        have eq : (fun i y => A l i y ∨ i=a ∧ withRow b (A l) s (swap c j y))
            = A ((a,j)::l) := by
          funext i y; rw [row]; simp only [A,List.mem_cons,Prod.mk.injEq]; grind
        rw [eq] at corr; exact compose ih corr
      · have eq : A ((a,j)::l)=A l := by
          funext i y; simp only [A,List.mem_cons,Prod.mk.injEq]; grind
        rw [eq]; exact ih
  let all := (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))
  have allMem (i : Fin m) (j : Fin n) : (i,j)∈all := by
    apply List.mem_flatMap.mpr; refine ⟨i,by simp,?_⟩
    exact List.mem_map.mpr ⟨j,by simp,rfl⟩
  have eq : A all=(fun i j => cell s c i j ∨ i≠s ∧ T i j) := by
    funext i j; simp [A,allMem]
  simpa only [eq] using aux all

theorem finishSeed (T : Mat R (Fin n)) [DecidableEq R] (b s : R) (c : Fin n)
    (ne : s≠b) (seed : T s c) (full : ∀ j,T b j) :
    Reach (withRow b (fun i j => cell s c i j ∨ i≠s ∧ T i j)) T := by
  classical
  let P (k : Nat) : Mat R (Fin n) := fun i j =>
    (i=s ∧ (j=c ∨ T s j ∧ j.val<k)) ∨ (i≠s ∧ T i j)
  have aux (k) (le : k≤n) : Reach (withRow b (P 0)) (withRow b (P k)) := by
    induction k with
    | zero => exact .nil
    | succ k ih =>
      let d : Fin n := ⟨k,by omega⟩
      by_cases td : T s d
      · have corr := copyWord b s s (swap c d) (invSwap c d) (P k)
        have eq : (fun i j => P k i j ∨ i=s ∧ withRow b (P k) s (swap c d j))=P (k+1) := by
          funext i j
          by_cases ec : j=c
          · subst j; simp [P,withRow,ne]; grind
          · by_cases ed : j=d
            · subst j; by_cases dc : d=c
              · exact False.elim (ec dc)
              · simp [P,withRow,swap,ne,dc,td,d,or_comm]
            · have jk : j.val≠k := fun e => ed (Fin.ext e)
              have same : j.val<k+1 ↔ j.val<k := by omega
              simp [P,withRow,swap,ec,ed,same,ne]; grind
        rw [eq] at corr; exact compose (ih (by omega)) corr
      · have eq : P (k+1)=P k := by
          funext i j; by_cases ed : j=d
          · subst j; simp [P,td]
          · have jk : j.val≠k := fun e => ed (Fin.ext e)
            have same : j.val<k+1 ↔ j.val<k := by omega
            simp [P,same]
        rw [eq]; exact ih (by omega)
  have start : P 0=(fun i j => cell s c i j ∨ i≠s ∧ T i j) := by
    funext i j; simp [P,cell]
  have dst : withRow b (P n)=T := by
    funext i j; simp only [withRow,P,j.isLt,and_true]; apply propext; grind
  simpa only [start,dst] using aux n (Nat.le_refl n)

theorem fullRowReach (T : Mat (Fin m) (Fin n)) (r₀ b : Fin m) (c₀ : Fin n)
    (full : ∀ j,T b j) (legal : ∃ j,T r₀ j) : Reach (cell r₀ c₀) T := by
  classical
  have build (s : Fin m) (c : Fin n) (ne : s≠b) (seed : T s c) (choice : r₀=b ∨ r₀=s) :=
    compose (compose (startSeed b r₀ s c₀ c choice) (fillExcept T b s c ne))
      (finishSeed T b s c ne seed full)
  by_cases rb : r₀=b
  · by_cases extra : ∃ s c,s≠b ∧ T s c
    · obtain ⟨s,c,ne,h⟩ := extra; exact build s c ne h (Or.inl rb)
    · have eq : T=(fun i _ => i=r₀) := by
        funext i j; apply propext; constructor
        · intro h; apply Classical.byContradiction; intro ne; exact extra ⟨i,j,fun e => ne (e.trans rb.symm),h⟩
        · rintro rfl; exact rb.symm ▸ full j
      rw [eq]; exact fullLine _ _
  · obtain ⟨c,h⟩ := legal; exact build r₀ c rb h (Or.inr rfl)
end ShuffleSecond
#print axioms ShuffleSecond.fullRowReach

namespace ShuffleSecond
variable {R C : Type}

abbrev Letter (R C : Type) := (R → R) × (C → C)
def run (S : Mat R C) : List (Letter R C) → Mat R C
  | [] => S
  | a::w => step a.1 a.2 (run S w)

/-- The row relation induced by the identity and row branches of a word. -/
def rowRel : List (Letter R C) → R → R → Prop
  | [],x,i => x=i
  | a::w,x,i => rowRel w x i ∨ ∃ y,rowRel w x y ∧ a.1 y=i

theorem rowRelRefl (w : List (Letter R C)) (x : R) : rowRel w x x := by
  induction w with
  | nil => rfl
  | cons a w ih => exact Or.inl ih

theorem rowRelEdge (w : List (Letter R C)) (a : Letter R C) (mem : a∈w) (x : R) :
    rowRel w x (a.1 x) := by
  induction w with
  | nil => simp at mem
  | cons b w ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact Or.inr ⟨x,rowRelRefl _ _,rfl⟩
    · exact Or.inl (ih m)

theorem cleanSlice (S : Mat R C) (w : List (Letter R C)) (j : C)
    (clean : ∀ a ∈ w,∀ y,a.2 y=j ↔ y=j) :
    ∀ i,run S w i j ↔ ∃ x,S x j ∧ rowRel w x i := by
  induction w with
  | nil => intro i; exact ⟨fun h => ⟨i,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  | cons a w ih =>
    have rest := ih (fun b m => clean b (List.mem_cons_of_mem _ m))
    have last := clean a (List.mem_cons_self)
    intro i; constructor
    · rintro (⟨y,hy,ey⟩|⟨z,hz,ez⟩)
      · obtain ⟨x,hx,rel⟩ := (rest y).mp hy
        exact ⟨x,hx,Or.inr ⟨y,rel,ey⟩⟩
      · have eq : z=j := (last z).mp ez
        obtain ⟨x,hx,rel⟩ := (rest i).mp (eq ▸ hz)
        exact ⟨x,hx,Or.inl rel⟩
    · rintro ⟨x,hx,rel|⟨y,rel,ey⟩⟩
      · exact Or.inr ⟨j,(rest i).mpr ⟨x,hx,rel⟩,(last j).mpr rfl⟩
      · exact Or.inl ⟨y,(rest y).mpr ⟨x,hx,rel⟩,ey⟩

end ShuffleSecond
#print axioms ShuffleSecond.cleanSlice
#print axioms ShuffleSecond.rowRelEdge
