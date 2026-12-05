import Std

namespace Shuffle

abbrev Mat (R C : Type) := R → C → Prop

def cell (r : R) (c : C) : Mat R C := fun i j => i = r ∧ j = c

def step (f : R → R) (g : C → C) (S : Mat R C) : Mat R C :=
  fun i j => (∃ x, S x j ∧ f x = i) ∨ (∃ y, S i y ∧ g y = j)

inductive Path {R C : Type} : Nat → Mat R C → Mat R C → Prop where
  | nil (S) : Path 0 S S
  | snoc : Path n S T → (f : R → R) → (g : C → C) →
      Path (n+1) S (step f g T)

variable {R C : Type} {S T U : Mat R C} {n k : Nat}
theorem appendPath (p : Path n S T) (q : Path k T U) : Path (n+k) S U := by
  induction q with
  | nil => exact p
  | snoc _ f g ih => exact .snoc (ih p) f g

abbrev Fib (b : C → Nat) := (c : C) × Fin (b c + 1)

def front (b : C → Nat) (s : Nat) (T : Mat R C) : Mat R (Fib b) :=
  fun i z => T i z.1 ∧ z.2.val < s

def baseMap (b : C → Nat) (g : C → C) (z : Fib b) : Fib b :=
  if z.2.val = 0 then ⟨g z.1, 0⟩ else z

theorem singleFront (b : C → Nat) (r : R) (c : C) :
    front b 1 (cell r c) = cell r (⟨c,0⟩ : Fib b) := by
  funext i z; apply propext; rcases z with ⟨j,v⟩
  constructor
  · rintro ⟨⟨hi,hj⟩,hv⟩
    change j = c at hj
    subst j
    have h : v = 0 := Fin.ext (by change v.val = 0; dsimp at hv; omega)
    subst v
    exact ⟨hi,rfl⟩
  · rintro ⟨hi,h⟩
    cases h
    exact ⟨⟨hi,rfl⟩,by exact Nat.zero_lt_succ 0⟩

theorem baseStep (b : C → Nat) (S : Mat R C) (f : R → R) (g : C → C) :
    step f (baseMap b g) (front b 1 S) = front b 1 (step f g S) := by
  funext i z; apply propext; rcases z with ⟨j,v⟩
  constructor
  · rintro (⟨x,⟨hx,hv⟩,hf⟩ | ⟨⟨y,w⟩,⟨hy,hw⟩,hg⟩)
    · exact ⟨Or.inl ⟨x,hx,hf⟩,hv⟩
    · have h0 : w.val = 0 := by dsimp at hw; omega
      have hb : baseMap b g ⟨y,w⟩ = ⟨g y,0⟩ := by simp [baseMap,h0]
      rw [hb] at hg
      cases hg
      exact ⟨Or.inr ⟨y,hy,rfl⟩,by exact Nat.zero_lt_succ 0⟩
  · rintro ⟨(⟨x,hx,hf⟩ | ⟨y,hy,hg⟩),hv⟩
    · exact Or.inl ⟨x,⟨hx,hv⟩,hf⟩
    · change g y = j at hg
      subst j
      have h : v = 0 := Fin.ext (by change v.val = 0; dsimp at hv; omega)
      subst v
      exact Or.inr ⟨⟨y,0⟩,⟨hy,by exact Nat.zero_lt_succ 0⟩,by simp [baseMap]⟩

theorem liftPath (b : C → Nat) (p : Path n S T) :
    Path n (front b 1 S) (front b 1 T) := by
  induction p with
  | nil => exact .nil _
  | snoc _ f g ih => rw [← baseStep]; exact .snoc ih f (baseMap b g)

def spread (b : C → Nat) (s : Nat) (z : Fib b) : Fib b :=
  if h : z.2.val + s < b z.1 + 1 then ⟨z.1,⟨z.2.val+s,h⟩⟩ else z

theorem spreadStep (b : C → Nat) (s : Nat) (T : Mat R C) :
    step id (spread b s) (front b s T) = front b (s+s) T := by
  funext i z; apply propext; rcases z with ⟨j,v⟩
  constructor
  · rintro (⟨x,⟨hx,hv⟩,hf⟩ | ⟨⟨y,w⟩,⟨hy,hw⟩,hg⟩)
    · change x = i at hf; subst x; exact ⟨hx,by dsimp at *; omega⟩
    · unfold spread at hg
      split at hg <;> cases hg <;> exact ⟨hy,by dsimp at *; omega⟩
  · rintro ⟨ht,hv⟩
    change v.val < s+s at hv
    by_cases h : v.val < s
    · exact Or.inl ⟨i,⟨ht,h⟩,rfl⟩
    · let w : Fin (b j+1) := ⟨v.val-s,by have := v.isLt; omega⟩
      have add : w.val+s=v.val := by dsimp [w]; omega
      have ok : w.val+s<b j+1 := add ▸ v.isLt
      exact Or.inr ⟨⟨j,w⟩,⟨ht,by dsimp [w]; omega⟩,by
        simp only [spread,ok,dif_pos]
        exact congrArg (Sigma.mk j) (Fin.ext add)⟩

theorem expand (b : C → Nat) (T : Mat R C) (k : Nat) :
    Path k (front b 1 T) (front b (2^k) T) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    have h := Path.snoc ih id (spread b (2^k))
    rw [spreadStep] at h
    simpa [Nat.pow_succ,Nat.mul_two] using h

theorem cloneBound (b : C → Nat) (r : R) (c : C)
    (p : Path n (cell r c) T) (h : ∀ j, b j + 1 ≤ 2^k) :
    Path (n+k) (cell r (⟨c,0⟩ : Fib b)) (fun i z => T i z.1) := by
  have a := appendPath (liftPath b p) (expand b T k)
  rw [singleFront] at a
  have e : front b (2^k) T = (fun i z => T i z.1) := by
    funext i z; apply propext
    exact ⟨And.left,fun ht => ⟨ht,Nat.lt_of_lt_of_le z.2.isLt (h z.1)⟩⟩
  rwa [e] at a

end Shuffle

namespace Shuffle
variable {R C : Type}
theorem pointsOfPath (r : R) (c : C) (p : Path n (cell r c) T) :
    ∃ xs : List (R × C), xs.length = 2^n ∧ ∀ i j, T i j ↔ (i,j) ∈ xs := by
  generalize h : cell r c = S at p
  induction p with
  | nil S =>
    subst S
    exact ⟨[(r,c)],rfl,by intro i j; simp [cell,Prod.ext_iff]⟩
  | snoc _ f g ih =>
    obtain ⟨xs,hlen,he⟩ := ih h
    refine ⟨xs.map (fun x => (f x.1,x.2)) ++ xs.map (fun x => (x.1,g x.2)),?_,?_⟩
    · simp [hlen,Nat.pow_succ,Nat.mul_two]
    · intro i j
      simp only [List.mem_append,List.mem_map]
      constructor
      · rintro (⟨a,ha,eq⟩ | ⟨b,hb,eq⟩)
        · exact Or.inl ⟨(a,j),(he a j).1 ha,Prod.ext eq rfl⟩
        · exact Or.inr ⟨(i,b),(he i b).1 hb,Prod.ext rfl eq⟩
      · rintro (⟨⟨a,b⟩,hab,eq⟩ | ⟨⟨a,b⟩,hab,eq⟩)
        · cases eq; exact Or.inl ⟨a,(he a b).2 hab,rfl⟩
        · cases eq; exact Or.inr ⟨b,(he a b).2 hab,rfl⟩

inductive Four where | a | c | b | d
deriving DecidableEq

def next : Four → Four
  | .a => .c | .c => .b | .b => .d | .d => .a

def prev : Four → Four
  | .a => .d | .c => .a | .b => .c | .d => .b

def turn : Sum Four C → Sum Four C
  | .inl x => .inl (next x) | .inr y => .inr y

def back : Sum Four C → Sum Four C
  | .inl x => .inl (prev x) | .inr y => .inr y

theorem turnBack (x : Sum Four C) : turn (back x) = x := by
  cases x with | inl x => cases x <;> rfl | inr => rfl

theorem backTurn (x : Sum Four C) : back (turn x) = x := by
  cases x with | inl x => cases x <;> rfl | inr => rfl

abbrev Table := Mat R (Sum Four C)
def pred4 (T : Table (R:=R) (C:=C)) : Table (R:=R) (C:=C) :=
  fun i j => T i j ∧ T i (turn j)

def balance (T : Table (R:=R) (C:=C)) : Prop := ∀ i,
  (T i (.inl .a) ∨ T i (.inl .b)) ↔ (T i (.inl .c) ∨ T i (.inl .d))

def ant4 (T : Table (R:=R) (C:=C)) : Prop := ∀ x y : Four, x ≠ y →
  ∃ i, T i (.inl x) ∧ ¬ T i (.inl y)

def Legal (T : Mat R C) (r : R) (c : C) : Prop :=
  (∃ j, T r j) ∧ (∃ i, T i c)

theorem near4 {T : Table (R:=R) (C:=C)} (h : balance T)
    (i : R) (j : Sum Four C) (ht : T i j) : T i (back j) ∨ T i (turn j) := by
  cases j with
  | inr y => exact Or.inl ht
  | inl x =>
    cases x with
    | a => exact ((h i).1 (Or.inl ht)).symm
    | b => exact (h i).1 (Or.inr ht)
    | c => exact (h i).2 (Or.inl ht)
    | d => exact ((h i).2 (Or.inr ht)).symm

theorem restore4 {T : Table (R:=R) (C:=C)} (h : balance T) :
    step id turn (pred4 T) = T := by
  funext i j; apply propext
  constructor
  · rintro (⟨x,hx,eq⟩ | ⟨y,hy,eq⟩)
    · change x=i at eq; subst x; exact hx.1
    · subst j; exact hy.2
  · intro ht
    rcases near4 h i j ht with hb|hn
    · exact Or.inr ⟨back j,⟨hb,by simpa [turnBack] using ht⟩,turnBack j⟩
    · exact Or.inl ⟨i,⟨ht,hn⟩,rfl⟩

theorem adjacent4 {T : Table (R:=R) (C:=C)} (h : balance T) (a : ant4 T)
    (x : Four) : ∃ i, pred4 T i (.inl x) := by
  cases x with
  | a =>
    obtain ⟨i,hi,ho⟩ := a .a .d (by decide)
    exact ⟨i,hi,((h i).1 (Or.inl hi)).resolve_right ho⟩
  | c =>
    obtain ⟨i,hi,ho⟩ := a .c .a (by decide)
    exact ⟨i,hi,((h i).2 (Or.inl hi)).resolve_left ho⟩
  | b =>
    obtain ⟨i,hi,ho⟩ := a .b .c (by decide)
    exact ⟨i,hi,((h i).1 (Or.inr hi)).resolve_left ho⟩
  | d =>
    obtain ⟨i,hi,ho⟩ := a .d .b (by decide)
    exact ⟨i,hi,((h i).2 (Or.inr hi)).resolve_right ho⟩

theorem reduction4 {T : Table (R:=R) (C:=C)} (h : balance T) (a : ant4 T)
    (legal : Legal T r c) :
    Legal (pred4 T) r c ∧
    (∀ i j, pred4 T i j → T i j) ∧
    (∃ i j, T i j ∧ ¬ pred4 T i j) ∧ step id turn (pred4 T) = T := by
  refine ⟨⟨?_,?_⟩,fun _ _ hp => hp.1,?_,restore4 h⟩
  · obtain ⟨j,hj⟩ := legal.1
    rcases near4 h r j hj with hb|hn
    · exact ⟨back j,hb,by simpa [turnBack] using hj⟩
    · exact ⟨j,hj,hn⟩
  · cases c with
    | inl x => exact adjacent4 h a x
    | inr y =>
      obtain ⟨i,hi⟩ := legal.2
      exact ⟨i,hi,hi⟩
  · obtain ⟨i,hi,hn⟩ := a .a .c (by decide)
    exact ⟨i,.inl .a,hi,fun hp => hn hp.2⟩
end Shuffle
#print axioms Shuffle.cloneBound
#print axioms Shuffle.pointsOfPath
#print axioms Shuffle.reduction4

namespace Shuffle
variable {R C E : Type}

abbrev Packet (T : Mat R C) (z : R) :=
  { p : R × C // T p.1 p.2 ∧ p.1 ≠ z }

abbrev Site (T : Mat R C) (z : R) (E : Type) :=
  Sum C (Sum (Packet T z) E)

def staged (T : Mat R C) (r z : R) : Mat R (Site T z E) := fun i j =>
  match j with
  | .inl c => i = z ∧ T z c
  | .inr (.inl p) => i = p.val.1
  | .inr (.inr _) => i = r

def finalTable (T : Mat R C) (r z : R) : Mat R (Site T z E) := fun i j =>
  match j with | .inl c => T i c | .inr _ => i = r

def sendRow [DecidableEq R] (r z i : R) := if i = z then z else r

def sendCol (T : Mat R C) (z : R) : Site T z E → Site T z E
  | .inl c => .inl c
  | .inr (.inl p) => .inl p.val.2
  | .inr (.inr e) => .inr (.inr e)

theorem stagingStep [DecidableEq R] (T : Mat R C) (r z : R) :
    step (sendRow r z) (sendCol T z) (staged (E:=E) T r z) = finalTable T r z := by
  funext i j; apply propext
  constructor
  · rintro (⟨x,hx,he⟩ | ⟨y,hy,he⟩)
    · subst i
      cases j with
      | inl c =>
        obtain ⟨eq,ht⟩ := hx
        subst x; simpa [sendRow,finalTable] using ht
      | inr w =>
        cases w with
        | inl p =>
          change x = p.val.1 at hx
          subst x; simp [sendRow,p.property.2,finalTable]
        | inr e =>
          change x = r at hx
          subst x; by_cases eq : r=z <;> simp [finalTable,sendRow,eq]
    · subst j
      cases y with
      | inl c =>
        obtain ⟨eq,ht⟩ := hy
        subst i; exact ht
      | inr w =>
        cases w with
        | inl p =>
          change i = p.val.1 at hy
          subst i; exact p.property.1
        | inr e => exact hy
  · intro ht
    cases j with
    | inl c =>
      change T i c at ht
      by_cases eq : i=z
      · subst i
        exact Or.inr ⟨.inl c,⟨rfl,ht⟩,rfl⟩
      · exact Or.inr ⟨.inr (.inl ⟨(i,c),ht,eq⟩),rfl,rfl⟩
    | inr w =>
      change i = r at ht
      subst i
      cases w with
      | inl p =>
        exact Or.inl ⟨p.val.1,rfl,by simp [sendRow,p.property.2]⟩
      | inr e => exact Or.inr ⟨.inr (.inr e),rfl,rfl⟩

theorem stagedFunctional (T : Mat R C) (r z : R) (i k : R) (j : Site T z E)
    (hi : staged T r z i j) (hk : staged T r z k j) : i=k := by
  cases j with
  | inl c => exact hi.1.trans hk.1.symm
  | inr w => cases w <;> exact hi.trans hk.symm

theorem stagingLegal (T : Mat R C) (r z i : R) (e : E) (j : Site T z E)
    (ht : Legal (finalTable T r z) i j)
    (hc : ∀ c, j = .inl c → T z c) : Legal (staged T r z) i j := by
  classical
  constructor
  · obtain ⟨y,hy⟩ := ht.1
    cases y with
    | inl c =>
      change T i c at hy
      by_cases eq : i = z
      · subst i; exact ⟨.inl c,rfl,hy⟩
      · exact ⟨.inr (.inl ⟨(i,c),hy,eq⟩),rfl⟩
    | inr w => exact ⟨.inr (.inr e),hy⟩
  · cases j with
    | inl c => exact ⟨z,rfl,hc c rfl⟩
    | inr w =>
      cases w with
      | inl p => exact ⟨p.val.1,rfl⟩
      | inr f => exact ⟨r,rfl⟩
end Shuffle
#print axioms Shuffle.stagingStep
#print axioms Shuffle.stagedFunctional
#print axioms Shuffle.stagingLegal

namespace Shuffle

def band (s : Nat) (i : Fin m) : Fin m :=
  if i.val < s then
    if h : i.val+s < m then ⟨i.val+s,h⟩ else i
  else if i.val < s+s then ⟨i.val-s,by have := i.isLt; omega⟩ else i

theorem bandTwice (s : Nat) (i : Fin m) : band s (band s i) = i := by
  apply Fin.ext
  unfold band
  split <;> split <;> simp only <;> split <;> split <;> simp_all <;> omega

def rowImg (f : R → R) (S : Mat R C) : Mat R C := fun i j => ∃ x, S x j ∧ f x=i
def colImg (g : C → C) (S : Mat R C) : Mat R C := fun i j => ∃ y, S i y ∧ g y=j

theorem squareStep (f : R → R) (g : C → C) (hf : ∀ x, f (f x)=x)
    (hg : ∀ x, g (g x)=x) (S : Mat R C) :
    step f g (step f g S) =
      (fun i j => S i j ∨ ∃ x y, S x y ∧ f x=i ∧ g y=j) := by
  funext i j; apply propext
  constructor
  · rintro (⟨x,(⟨u,h,h1⟩|⟨v,h,h1⟩),h2⟩ | ⟨y,(⟨u,h,h1⟩|⟨v,h,h1⟩),h2⟩)
    · rw [← h2,← h1,hf]; exact Or.inl h
    · exact Or.inr ⟨x,v,h,h2,h1⟩
    · exact Or.inr ⟨u,y,h,h1,h2⟩
    · rw [← h2,← h1,hg]; exact Or.inl h
  · rintro (h|⟨x,y,h,h1,h2⟩)
    · exact Or.inl ⟨f i,Or.inl ⟨i,h,rfl⟩,hf i⟩
    · exact Or.inl ⟨x,Or.inr ⟨y,h,h2⟩,h1⟩

def diag (m s : Nat) : Mat (Fin m) (Fin m) := fun i j => i=j ∧ i.val<s

theorem diagStep (m s : Nat) :
    step (band s) (band s) (step (band s) (band s) (diag m s)) =
      diag m (s+s) := by
  rw [squareStep _ _ (bandTwice s) (bandTwice s)]
  funext i j; apply propext
  constructor
  · rintro (⟨eq,lt⟩ | ⟨x,y,⟨eq,lt⟩,h1,h2⟩)
    · exact ⟨eq,by omega⟩
    · subst y; subst i; subst j
      refine ⟨rfl,?_⟩
      unfold band; simp only [if_pos lt]; split <;> (try dsimp) <;> omega
  · rintro ⟨eq,lt⟩
    subst j
    by_cases h : i.val < s
    · exact Or.inl ⟨rfl,h⟩
    · let x : Fin m := ⟨i.val-s,by have := i.isLt; omega⟩
      have hx : x.val < s := by dsimp [x]; omega
      have eq : band s x=i := by
        apply Fin.ext
        have ok : x.val+s<m := by dsimp [x]; have := i.isLt; omega
        simp [band,hx,ok,x]; omega
      exact Or.inr ⟨x,x,⟨rfl,hx⟩,eq,eq⟩

theorem diagPath (m k : Nat) : Path (2*k) (diag m 1) (diag m (2^k)) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    have p := (ih.snoc (band (2^k)) (band (2^k))).snoc (band (2^k)) (band (2^k))
    rw [diagStep] at p
    simpa [Nat.mul_succ,Nat.pow_succ,Nat.mul_two,Nat.add_assoc] using p

end Shuffle
#print axioms Shuffle.diagPath

namespace Shuffle
def Sub (S T : Mat R C) := ∀ i j, S i j → T i j

theorem stepMono (f : R → R) (g : C → C) (h : Sub S T) :
    Sub (step f g S) (step f g T) := by
  intro i j
  rintro (⟨x,hx,eq⟩|⟨y,hy,eq⟩)
  · exact Or.inl ⟨x,h _ _ hx,eq⟩
  · exact Or.inr ⟨y,h _ _ hy,eq⟩

theorem spreadCol (b : C → Nat) (s : Nat) (z : Fib b) :
    (spread b s z).1=z.1 := by unfold spread; split <;> rfl

theorem spreadUpper (b : C → Nat) (s : Nat) (T : Mat R C) :
    Sub (step id (spread b s) (fun i z => T i z.1)) (fun i z => T i z.1) := by
  intro i j
  rintro (⟨x,h,eq⟩|⟨y,h,eq⟩)
  · change x=i at eq; subst x; exact h
  · subst j; simpa only [spreadCol] using h

theorem fillPartial (b : C → Nat) (T : Mat R C) (S : Mat R (Fib b)) (k : Nat)
    (lo : Sub (front b 1 T) S) (hi : Sub S (fun i z => T i z.1))
    (cap : ∀ j, b j + 1 ≤ 2^k) :
    Path k S (fun i z => T i z.1) := by
  have aux (t : Nat) : ∃ U, Path t S U ∧ Sub (front b (2^t) T) U ∧
      Sub U (fun i z => T i z.1) := by
    induction t with
    | zero => exact ⟨S,.nil _,lo,hi⟩
    | succ t ih =>
      obtain ⟨U,p,l,h⟩ := ih
      refine ⟨_,p.snoc id (spread b (2^t)),?_,?_⟩
      · have mono := stepMono id (spread b (2^t)) l
        rw [spreadStep] at mono
        simpa [Nat.pow_succ,Nat.mul_two] using mono
      · exact fun i z hz => spreadUpper b _ T i z ((stepMono id _ h) i z hz)
  obtain ⟨U,p,l,h⟩ := aux k
  have eq : U = (fun i z => T i z.1) := by
    funext i z
    exact propext ⟨h i z,fun ht => l i z ⟨ht,Nat.lt_of_lt_of_le z.2.isLt (cap z.1)⟩⟩
  rwa [eq] at p
end Shuffle
#print axioms Shuffle.fillPartial

namespace Shuffle
variable {R C : Type}
def swapTwo [DecidableEq R] (a b x : R) : R := if x=a then b else if x=b then a else x

theorem swapInv [DecidableEq R] (a b x : R) : swapTwo a b (swapTwo a b x)=x := by
  by_cases h : a=b
  · subst b; by_cases hx : x=a <;> simp [swapTwo,hx]
  · by_cases hx : x=a
    · subst x; simp [swapTwo,Ne.symm h]
    · by_cases hy : x=b
      · subst x; simp [swapTwo,Ne.symm h]
      · simp [swapTwo,hx,hy]

def relabel (f : R → R) (g : C → C) (S : Mat R C) : Mat R C :=
  fun i j => S (f i) (g j)

theorem mapPath (u : R → R) (v : C → C) (hu : ∀ i,u (u i)=i)
    (hv : ∀ j,v (v j)=j) (p : Path n S T) :
    Path n (relabel u v S) (relabel u v T) := by
  induction p with
  | nil => exact .nil _
  | @snoc n A B p f g ih =>
    have eq : step (fun i => u (f (u i))) (fun j => v (g (v j))) (relabel u v B) =
        relabel u v (step f g B) := by
      funext i j; apply propext
      constructor
      · rintro (⟨x,h,e⟩|⟨y,h,e⟩)
        · exact Or.inl ⟨u x,h,by rw [← e,hu]⟩
        · exact Or.inr ⟨v y,h,by rw [← e,hv]⟩
      · rintro (⟨x,h,e⟩|⟨y,h,e⟩)
        · exact Or.inl ⟨u x,by simpa [relabel,hu] using h,by simp [hu,e]⟩
        · exact Or.inr ⟨v y,by simpa [relabel,hv] using h,by simp [hv,e]⟩
    rw [← eq]; exact ih.snoc _ _

theorem anyDiagonal (m k : Nat) (r c : Fin (m+1)) (cap : m+1 ≤ 2^k) :
    Path (2*k+1) (cell r c) (fun i j : Fin (m+1) => i=j) := by
  let u := swapTwo (0 : Fin (m+1)) r
  let v := swapTwo (0 : Fin (m+1)) c
  have hu := swapInv (0 : Fin (m+1)) r
  have hv := swapInv (0 : Fin (m+1)) c
  have u0 : u 0=r := by simp [u,swapTwo]
  have v0 : v 0=c := by simp [v,swapTwo]
  have src : relabel u v (diag (m+1) 1) = cell r c := by
    funext i j; apply propext
    constructor
    · rintro ⟨e,h⟩
      have zi : u i=0 := Fin.ext (by change (u i).val=0; omega)
      have zj : v j=0 := e ▸ zi
      exact ⟨by rw [← hu i,show swapTwo 0 r i=0 from zi]; exact u0,
        by rw [← hv j,show swapTwo 0 c j=0 from zj]; exact v0⟩
    · rintro ⟨eq,eq'⟩
      subst i; subst j
      have e : u r=0 := by rw [← u0]; exact hu _
      have e' : v c=0 := by rw [← v0]; exact hv _
      change u r=v c ∧ (u r).val<1
      simp [e,e']
  have dst : step (fun i => v (u i)) (fun j => u (v j))
      (relabel u v (diag (m+1) (2^k))) = (fun i j => i=j) := by
    funext i j; apply propext
    constructor
    · rintro (⟨x,⟨e,_⟩,eq⟩ | ⟨y,⟨e,_⟩,eq⟩)
      · change u x=v j at e; exact eq.symm.trans ((congrArg v e).trans (hv _))
      · change u i=v y at e; exact (hu _).symm.trans ((congrArg u e).trans eq)
    · rintro rfl
      refine Or.inl ⟨u (v i),⟨hu _,Nat.lt_of_lt_of_le (u (u (v i))).isLt cap⟩,?_⟩
      change v (u (u (v i)))=i
      rw [show u (u (v i))=v i from hu _]; exact hv _
  have p := (mapPath u v hu hv (diagPath (m+1) k)).snoc (fun i => v (u i)) (fun j => u (v j))
  rwa [src,dst] at p

end Shuffle
#print axioms Shuffle.anyDiagonal
namespace Shuffle
variable {R C D : Type}

/-- Embed the active columns into a larger alphabet of column labels. -/
def embedCols (u : C → D) (S : Mat R C) : Mat R D :=
  fun i d => ∃ c, S i c ∧ u c = d

theorem embedPath (u : C → D) (v : D → C) (hv : ∀ c,v (u c)=c) (p : Path n S T) :
    Path n (embedCols u S) (embedCols u T) := by
  induction p with
  | nil => exact .nil _
  | @snoc n A B p f g ih =>
    have eq : step f (fun d => u (g (v d))) (embedCols u B) = embedCols u (step f g B) := by
      funext i d; apply propext; constructor
      · rintro (⟨x,⟨c,h,e⟩,ef⟩|⟨y,⟨c,h,e⟩,eg⟩)
        · exact ⟨c,Or.inl ⟨x,h,ef⟩,e⟩
        · subst y; exact ⟨g c,Or.inr ⟨c,h,rfl⟩,by simpa [hv] using eg⟩
      · rintro ⟨c,(⟨x,h,ef⟩|⟨y,h,eg⟩),e⟩
        · exact Or.inl ⟨x,⟨c,h,e⟩,ef⟩
        · exact Or.inr ⟨u y,⟨y,h,rfl⟩,by simpa [hv,eg] using e⟩
    rw [← eq]; exact ih.snoc _ _

theorem embedCell (u : C → D) (r : R) (c : C) :
    embedCols u (cell r c) = cell r (u c) := by
  funext i d; apply propext; constructor
  · rintro ⟨j,⟨hi,hj⟩,e⟩; exact ⟨hi,e.symm.trans (congrArg u hj)⟩
  · rintro ⟨hi,hd⟩; exact ⟨c,⟨hi,rfl⟩,hd.symm⟩

def overlay (A : Mat R R) (B : Mat R D) : Mat R (Sum R D) :=
  fun i => Sum.elim (A i) (B i)

def anch (i j : R) : Prop := i=j

theorem overlayCopy (B : Mat R D) (target : D) (takeRow : R → Prop)
    [DecidablePred takeRow] :
    step id (Sum.elim (fun r => if takeRow r then Sum.inr target else Sum.inl r) Sum.inr)
      (overlay anch B) =
    overlay anch (fun i d => B i d ∨ takeRow i ∧ target=d) := by
  funext i d; apply propext
  cases d with
  | inl j =>
    constructor
    · rintro (⟨x,h,e⟩|⟨y,h,e⟩)
      · change x=i at e; subst i; exact h
      · cases y with
        | inl r =>
          change i=r at h; subst r
          by_cases ht : takeRow i
          · simp [ht] at e
          · simpa [ht,overlay,anch] using e
        | inr y => cases e
    · intro h; exact Or.inl ⟨i,h,rfl⟩
  | inr j =>
    constructor
    · rintro (⟨x,h,e⟩|⟨y,h,e⟩)
      · change x=i at e; subst i; exact Or.inl h
      · cases y with
        | inl r =>
          change i=r at h; subst r
          by_cases ht : takeRow i
          · exact Or.inr ⟨ht,by simpa [ht] using e⟩
          · simp [ht] at e
        | inr y => cases e; exact Or.inl h
    · rintro (h|⟨ht,e⟩)
      · exact Or.inl ⟨i,h,rfl⟩
      · exact Or.inr ⟨.inl i,rfl,by simp [ht,e]⟩

theorem paint (T B : Mat R (Fin n)) (hB : Sub B T) :
    Path n (overlay anch B) (overlay anch T) := by
  classical
  let P (k : Nat) : Mat R (Fin n) := fun i j => B i j ∨ T i j ∧ j.val<k
  have h (k : Nat) (hk : k≤n) : Path k (overlay anch B) (overlay anch (P k)) := by
    induction k with
    | zero => simpa [P] using (Path.nil (overlay anch B))
    | succ k ih =>
      let j : Fin n := ⟨k,by omega⟩
      have p := (ih (by omega)).snoc id
        (Sum.elim (fun r => if T r j then Sum.inr j else Sum.inl r) Sum.inr)
      rw [overlayCopy] at p
      have eq : (fun i d => P k i d ∨ T i j ∧ j=d) = P (k+1) := by
        funext i d; apply propext
        by_cases e : d=j
        · subst d; simp [P,j]
        · have v : d.val≠k := fun h => e (Fin.ext h)
          have lt : (d.val<k+1) ↔ d.val<k := by omega
          simp [P,Ne.symm e,lt]
      rwa [eq] at p
  have eq : P n = T := by
    funext i j; exact propext ⟨fun h => h.elim (hB i j) And.left,fun h => Or.inr ⟨h,j.isLt⟩⟩
  simpa only [eq] using (h n (Nat.le_refl n))

theorem flood (B : Mat (Fin m) D) :
    Path m (overlay anch B) (overlay (fun _ _ => True) B) := by
  let A (k : Nat) : Mat (Fin m) (Fin m) := fun i j => i=j ∨ j.val<k
  have h (k : Nat) (hk : k≤m) : Path k (overlay anch B) (overlay (A k) B) := by
    induction k with
    | zero => have eq : A 0 = anch := by funext i j; simp [A,anch]
              rw [eq]; exact Path.nil _
    | succ k ih =>
      let j : Fin m := ⟨k,by omega⟩
      let g : Sum (Fin m) D → Sum (Fin m) D := Sum.elim (fun _ => .inl j) Sum.inr
      have eq : step id g (overlay (A k) B) = overlay (A (k+1)) B := by
        funext i d; apply propext
        cases d with
        | inl v =>
          change _ ↔ i=v ∨ v.val<k+1
          constructor
          · rintro (⟨x,h,e⟩|⟨y,h,e⟩)
            · change x=i at e; subst x; change i=v ∨ v.val<k at h; omega
            · cases y with
              | inl y => have ev : j=v := Sum.inl.inj e; subst v; exact Or.inr (Nat.lt_succ_self k)
              | inr y => cases e
          · intro H
            by_cases ev : j=v
            · subst v; exact Or.inr ⟨.inl i,Or.inl rfl,rfl⟩
            · have ne : v.val≠k := fun e => ev (Fin.ext e.symm)
              exact Or.inl ⟨i,show i=v ∨ v.val<k by omega,rfl⟩
        | inr v =>
          constructor
          · rintro (⟨x,h,e⟩|⟨y,h,e⟩)
            · change x=i at e; subst x; exact h
            · cases y with
              | inl y => cases e
              | inr y => cases e; exact h
          · intro hh; exact Or.inl ⟨i,hh,rfl⟩
      rw [← eq]; exact (ih (by omega)).snoc id g
  have eq : A m = (fun _ _ => True) := by
    funext i j; exact propext ⟨fun _ => True.intro,fun _ => Or.inr j.isLt⟩
  simpa only [eq] using (h m (Nat.le_refl m))

end Shuffle

namespace Shuffle

theorem startAnchor (m k : Nat) (D : Type) (r c : Fin (m+1)) (cap : m+1≤2^k) :
    Path (2*k+1) (cell r (Sum.inl c : Sum (Fin (m+1)) D))
      (overlay anch (fun _ _ => False)) := by
  let v : Sum (Fin (m+1)) D → Fin (m+1) := Sum.elim id (fun _ => c)
  have p := embedPath (D:=Sum (Fin (m+1)) D) Sum.inl v (fun _ => rfl)
    (anyDiagonal m k r c cap)
  rw [embedCell] at p
  have eq : embedCols (D:=Sum (Fin (m+1)) D) Sum.inl (fun i j : Fin (m+1) => i=j) =
      overlay anch (fun _ _ => False) := by
    funext i j; cases j <;> simp [embedCols,overlay,anch]
  rwa [eq] at p

theorem startOutside (m k : Nat) (r a : Fin (m+1)) (d : Fin n) (cap : m+1≤2^k) :
    Path (2*k+2) (cell r (Sum.inr d))
      (overlay anch (fun i j => i=a ∧ j=d)) := by
  let u := swapTwo (Sum.inl a : Sum (Fin (m+1)) (Fin n)) (Sum.inr d)
  have hu := swapInv (Sum.inl a : Sum (Fin (m+1)) (Fin n)) (Sum.inr d)
  have p := mapPath id u (fun _ => rfl) hu (startAnchor m k (Fin n) r a cap)
  have src : relabel id u (cell r (.inl a)) = cell r (.inr d) := by
    funext i j; cases j with
    | inl x => by_cases e : x=a <;> simp [relabel,u,swapTwo,cell,e]
    | inr x => by_cases e : x=d <;> simp [relabel,u,swapTwo,cell,e]
  rw [src] at p
  let B : Mat (Fin (m+1)) (Fin n) := fun i j => i=a ∧ j=d
  let A : Mat (Fin (m+1)) (Fin (m+1)) := fun i j => i=j ∧ j≠a
  have eq : relabel id u (overlay anch (fun _ _ => False)) = overlay A B := by
    funext i j; cases j with
    | inl x => by_cases e : x=a <;> simp [relabel,u,swapTwo,overlay,anch,A,B,e]
    | inr x => by_cases e : x=d <;> simp [relabel,u,swapTwo,overlay,anch,A,B,e]
  rw [eq] at p
  let g : Sum (Fin (m+1)) (Fin n) → Sum (Fin (m+1)) (Fin n) :=
    Sum.elim Sum.inl (fun j => if j=d then Sum.inl a else Sum.inr j)
  have dst : step id g (overlay A B) = overlay anch B := by
    funext i j; apply propext
    cases j with
    | inl x =>
      constructor
      · rintro (⟨t,h,e⟩|⟨y,h,e⟩)
        · change t=i at e; subst t; exact h.1
        · cases y with
          | inl y => cases e; exact h.1
          | inr y =>
            change i=a ∧ y=d at h; obtain ⟨rfl,rfl⟩ := h
            simpa [g,overlay,anch] using e
      · intro h; change i=x at h; subst x
        by_cases e : i=a
        · subst i; exact Or.inr ⟨.inr d,⟨rfl,rfl⟩,by simp [g]⟩
        · exact Or.inl ⟨i,⟨rfl,e⟩,rfl⟩
    | inr x =>
      constructor
      · rintro (⟨t,h,e⟩|⟨y,h,e⟩)
        · change t=i at e; subst t; exact h
        · cases y with
          | inl y => cases e
          | inr y =>
            change i=a ∧ y=d at h; obtain ⟨rfl,rfl⟩ := h
            simp [g] at e
      · intro h; exact Or.inl ⟨i,h,rfl⟩
  rw [← dst]; exact p.snoc id g

/-- Any rectangular binary relation, augmented by one full column per row,
is reachable from every legal choice of the two initial coordinates. -/
theorem fullColumnCompletion (m n : Nat) (T : Mat (Fin (m+1)) (Fin n))
    (r : Fin (m+1)) (c : Sum (Fin (m+1)) (Fin n))
    (legal : ∃ i, overlay (fun _ _ => True) T i c) :
    ∃ L, Path L (cell r c) (overlay (fun _ _ => True) T) := by
  have cap : m+1≤2^(m+1) := Nat.le_of_lt (Nat.lt_two_pow_self)
  cases c with
  | inl a =>
    have p := startAnchor m (m+1) (Fin n) r a cap
    exact ⟨_,appendPath (appendPath p (paint T _ (fun _ _ h => False.elim h))) (flood T)⟩
  | inr d =>
    obtain ⟨a,ha⟩ := legal
    have p := startOutside m (m+1) r a d cap
    have sub : Sub (fun i j => i=a ∧ j=d) T := by
      rintro i j ⟨rfl,rfl⟩; exact ha
    exact ⟨_,appendPath (appendPath p (paint T _ sub)) (flood T)⟩

end Shuffle
#print axioms Shuffle.fullColumnCompletion

namespace Shuffle
variable {R C : Type}

def cross (S : Mat R C) : Prop := (∃ b, ∀ j, S b j) ∧ (∃ d, ∀ i, S i d)
def topM : Mat R C := fun _ _ => True

theorem crossStep (f : R → R) (g : C → C) (h : cross S) : cross (step f g S) := by
  obtain ⟨⟨b,hb⟩,⟨d,hd⟩⟩ := h
  exact ⟨⟨f b,fun j => Or.inl ⟨b,hb j,rfl⟩⟩,⟨g d,fun i => Or.inr ⟨d,hd i,rfl⟩⟩⟩

theorem crossPath (p : Path k S T) (h : cross S) : cross T := by
  induction p with
  | nil => exact h
  | snoc _ f g ih => exact crossStep f g (ih h)

def foldAt (b : R) (E : R → Prop) [DecidablePred E] (i : R) := if E i then b else i

theorem eraseRectangle (S : Mat R C) (b : R) (d : C) (E : R → Prop) (F : C → Prop)
    [DecidablePred E] [DecidablePred F] (hb : ∀ j, S b j) (hd : ∀ i, S i d)
    (eb : ¬E b) (fd : ¬F d) :
    step (foldAt b E) (foldAt d F) S = (fun i j => S i j ∧ ¬(E i ∧ F j)) := by
  funext i j; apply propext
  constructor
  · rintro (⟨x,h,e⟩|⟨y,h,e⟩)
    · by_cases hx : E x
      · have eq : b=i := by simpa [foldAt,hx] using e
        rw [← eq]; exact ⟨hb j,fun q => eb q.1⟩
      · have eq : x=i := by simpa [foldAt,hx] using e
        rw [← eq]; exact ⟨h,fun q => hx q.1⟩
    · by_cases hy : F y
      · have eq : d=j := by simpa [foldAt,hy] using e
        rw [← eq]; exact ⟨hd i,fun q => fd q.2⟩
      · have eq : y=j := by simpa [foldAt,hy] using e
        rw [← eq]; exact ⟨h,fun q => hy q.2⟩
  · rintro ⟨h,hn⟩
    by_cases hi : E i
    · have hj : ¬F j := fun v => hn ⟨hi,v⟩
      exact Or.inr ⟨j,h,by simp [foldAt,hj]⟩
    · exact Or.inl ⟨i,h,by simp [foldAt,hi]⟩

theorem fromTop (T : Mat (Fin m) C) (hc : cross T) : Path m topM T := by
  classical
  obtain ⟨⟨b,hb⟩,⟨d,hd⟩⟩ := hc
  let A (k : Nat) : Mat (Fin m) C := fun i j => T i j ∨ k≤i.val
  have h (k : Nat) (hk : k≤m) : Path k topM (A k) := by
    induction k with
    | zero => have eq : A 0 = topM := by funext i j; simp [A,topM]
              rw [eq]; exact .nil _
    | succ k ih =>
      let a : Fin m := ⟨k,by omega⟩
      let E (i : Fin m) := i=a ∧ i≠b
      let F (j : C) := ¬T a j
      have eq := eraseRectangle (A k) b d E F (fun j => Or.inl (hb j))
        (fun i => Or.inl (hd i)) (fun v => v.2 rfl) (fun h => h (hd a))
      have dst : (fun i j => A k i j ∧ ¬(E i ∧ F j)) = A (k+1) := by
        funext i j; apply propext
        by_cases e : i=a
        · subst i; by_cases eb : a=b
          · simp [A,E,F,a,show T a j from eb ▸ hb j]
          · simp [A,E,F,eb]; simp [a]; omega
        · have ne : i.val≠k := fun v => e (Fin.ext v)
          have ee : k≤i.val ↔ k+1≤i.val := by omega
          simp [A,E,F,e,ee]
      rw [← dst,← eq]; exact (ih (by omega)).snoc _ _
  have eq : A m = T := by funext i j; simp [A,Nat.not_le_of_lt i.isLt]
  simpa only [eq] using h m (Nat.le_refl m)

theorem toTop (S : Mat (Fin m) (Fin n)) (hs : ∃ i j,S i j) :
    Path (m+n) S topM := by
  obtain ⟨a,b,h0⟩ := hs
  have rows (k : Nat) (hk : k≤m) : ∃ U, Path k S U ∧ U a b ∧ ∀ i : Fin m,i.val<k → U i b := by
    induction k with
    | zero => exact ⟨S,.nil _,h0,by simp⟩
    | succ k ih =>
      obtain ⟨U,p,hab,hi⟩ := ih (by omega)
      let r : Fin m := ⟨k,by omega⟩
      refine ⟨_,p.snoc (fun _ => r) id,Or.inr ⟨b,hab,rfl⟩,?_⟩
      intro i h
      by_cases e : i.val=k
      · exact Or.inl ⟨a,hab,Fin.ext e.symm⟩
      · exact Or.inr ⟨b,hi i (by omega),rfl⟩
  obtain ⟨U,p,_,H⟩ := rows m (Nat.le_refl m)
  have cols (k : Nat) (hk : k≤n) : ∃ V, Path k U V ∧ (∀ i,V i b) ∧
      ∀ i (j : Fin n), j.val<k → V i j := by
    induction k with
    | zero => exact ⟨U,.nil _,fun i => H i i.isLt,by simp⟩
    | succ k ih =>
      obtain ⟨V,q,hb,hc⟩ := ih (by omega)
      let d : Fin n := ⟨k,by omega⟩
      refine ⟨_,q.snoc id (fun _ => d),fun i => Or.inl ⟨i,hb i,rfl⟩,?_⟩
      intro i j h
      by_cases e : j.val=k
      · exact Or.inr ⟨b,hb i,Fin.ext e.symm⟩
      · exact Or.inl ⟨i,hc i j (by omega),rfl⟩
  obtain ⟨V,q,_,hv⟩ := cols n (Nat.le_refl n)
  have eq : V=topM := by funext i j; exact propext ⟨fun _ => True.intro,fun _ => hv i j j.isLt⟩
  exact eq ▸ appendPath p q

theorem terminalClass (m n : Nat) (T : Mat (Fin (m+1)) (Fin (n+1))) :
    (∃ k, Path k topM T) ↔ cross T := by
  constructor
  · rintro ⟨k,p⟩
    exact crossPath p ⟨⟨0,fun _ => True.intro⟩,⟨0,fun _ => True.intro⟩⟩
  · intro h; exact ⟨_,fromTop T h⟩

end Shuffle
#print axioms Shuffle.eraseRectangle
#print axioms Shuffle.toTop
#print axioms Shuffle.terminalClass


namespace Shuffle
variable {R C : Type}

theorem resetCross (S : Mat R C) (b : R) (d : C)
    (rows : ∀ i,∃ j,S i j) (cols : ∀ j,∃ i,S i j) :
    step (fun _ => b) (fun _ => d) S = (fun i j => i=b ∨ j=d) := by
  funext i j; apply propext; constructor
  · rintro (⟨_,_,e⟩|⟨_,_,e⟩)
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  · rintro (rfl|rfl)
    · obtain ⟨x,h⟩ := cols j; exact Or.inl ⟨x,h,rfl⟩
    · obtain ⟨y,h⟩ := rows i; exact Or.inr ⟨y,h,rfl⟩

theorem universalFromNonempty (m n : Nat) (T : Mat (Fin (m+1)) (Fin (n+1))) :
    (∀ S, (∃ i j,S i j) → ∃ k,Path k S T) ↔ cross T := by
  constructor
  · intro h
    exact (terminalClass m n T).mp (h topM ⟨0,0,True.intro⟩)
  · intro h S hS
    exact ⟨_,appendPath (toTop S hS) (fromTop T h)⟩

end Shuffle
#print axioms Shuffle.resetCross
#print axioms Shuffle.universalFromNonempty
namespace Shuffle
variable {R C : Type}

def rowRigid (S : Mat R C) : Prop := ∀ i k, (∀ j,S i j → S k j) → i=k
def colRigid (S : Mat R C) : Prop := ∀ j l, (∀ i,S i j → S i l) → j=l
def tr (S : Mat R C) : Mat C R := fun j i => S i j

theorem trPath (p : Path k S T) : Path k (tr S) (tr T) := by
  induction p with
  | nil => exact .nil _
  | @snoc k A B p f g ih =>
    have eq : tr (step f g B) = step g f (tr B) := by
      funext i j; apply propext; exact or_comm
    rw [eq]; exact ih.snoc g f

theorem rowTracks {S T : Mat R C} (p : Path k S T) : ∃ f : R → R,∀ i j,S i j → T (f i) j := by
  induction p with
  | nil => exact ⟨id,fun _ _ h => h⟩
  | snoc _ a b ih =>
    obtain ⟨f,h⟩ := ih
    exact ⟨fun i => a (f i), fun i j e => Or.inl ⟨_,h i j e,rfl⟩⟩

theorem finOnto (n : Nat) (f : Fin n → Fin n) (hf : ∀ i j,f i=f j → i=j) :
    ∀ j,∃ i,f i=j := by
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
    let u := swapTwo (f 0) 0
    have hu := swapInv (f 0) 0
    let g (i : Fin (n+1)) := u (f i)
    have g0 : g 0=0 := by simp [g,u,swapTwo]
    have hg (i j) (h : g i=g j) : i=j := by
      apply hf; exact (hu _).symm.trans ((congrArg u h).trans (hu _))
    have pos (i : Fin n) : (g i.succ).val≠0 := by
      intro e
      have h := hg i.succ 0 ((Fin.ext e).trans g0.symm)
      exact Fin.succ_ne_zero i h
    let v (i : Fin n) : Fin n := ⟨(g i.succ).val-1,by have := (g i.succ).isLt; have := pos i; omega⟩
    have hv (i : Fin n) : (v i).succ=g i.succ := by
      apply Fin.ext; change (g i.succ).val-1+1=_; have := pos i; omega
    have iv (i j : Fin n) (h : v i=v j) : i=j := by
      have e := hg i.succ j.succ ((hv i).symm.trans ((congrArg Fin.succ h).trans (hv j)))
      exact Fin.succ_inj.mp e
    have onto (z : Fin (n+1)) : ∃ i,g i=z := by
      refine Fin.cases ⟨0,g0⟩ (fun j => ?_) z
      obtain ⟨i,h⟩ := ih v iv j
      exact ⟨i.succ,(hv i).symm.trans (congrArg Fin.succ h)⟩
    intro z; obtain ⟨i,h⟩ := onto (u z)
    exact ⟨i,(hu _).symm.trans (congrArg u h) |>.trans (hu _)⟩

theorem rigidRowsTracks {S T : Mat (Fin m) C} (sr : rowRigid S)
    (p : ∃ f : Fin m → Fin m,∀ i j,S i j → T (f i) j)
    (q : ∃ g : Fin m → Fin m,∀ i j,T i j → S (g i) j) :
    ∃ f : Fin m → Fin m, (∀ j,∃ i,f i=j) ∧ (∀ i j,S i j ↔ T (f i) j) ∧
        (∀ i j,f i=f j → i=j) := by
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := q
  have inv (i) : g (f i)=i := (sr i _ (fun j h => hg _ j (hf i j h))).symm
  have inj (i j) (e : f i=f j) : i=j := (inv i).symm.trans ((congrArg g e).trans (inv j))
  exact ⟨f,finOnto m f inj,fun i j => ⟨hf i j,fun h => inv i ▸ hg _ j h⟩,inj⟩

def axisPermutes (S T : Mat R C) : Prop :=
  (∃ f : R → R,(∀ y,∃ x,f x=y) ∧ (∀ x y,f x=f y → x=y) ∧ ∀ i j,S i j ↔ T (f i) j) ∧
  (∃ g : C → C,(∀ y,∃ x,g x=y) ∧ (∀ x y,g x=g y → x=y) ∧ ∀ i j,S i j ↔ T i (g j))

theorem independentStep {S T : Mat R C} (h : axisPermutes S T) : Path 1 S T := by
  obtain ⟨⟨f,of',_,hf⟩,⟨g,_,_,hg⟩⟩ := h
  have eq : step f g S=T := by
    funext i j; apply propext; constructor
    · rintro (⟨x,h,rfl⟩|⟨y,h,rfl⟩)
      · exact (hf x j).mp h
      · exact (hg i y).mp h
    · intro ht; obtain ⟨x,rfl⟩ := of' i
      exact Or.inl ⟨x,(hf x j).mpr ht,rfl⟩
  rw [← eq]; exact (Path.nil _).snoc f g

theorem inverseAxis {S T : Mat R C} (h : axisPermutes S T) : axisPermutes T S := by
  classical
  have rev {A B : Type} (P Q : Mat A B) (f : A → A) (sur : ∀ y,∃ x,f x=y)
      (inj : ∀ x y,f x=f y → x=y) (h : ∀ i j,P i j ↔ Q (f i) j) :
      ∃ v : A → A,(∀ y,∃ x,v x=y) ∧ (∀ x y,v x=v y → x=y) ∧ ∀ i j,Q i j ↔ P (v i) j := by
    let v (y) := Classical.choose (sur y)
    have hv (y) : f (v y)=y := Classical.choose_spec (sur y)
    exact ⟨v,fun x => ⟨f x,inj _ _ (hv _)⟩,
      fun x y e => (hv x).symm.trans ((congrArg f e).trans (hv y)),
      fun i j => by simpa [hv] using (h (v i) j).symm⟩
  obtain ⟨⟨f,fs,fi,hf⟩,⟨g,gs,gi,hg⟩⟩ := h
  obtain ⟨v,vs,vi,hv⟩ := rev (tr S) (tr T) g gs gi (fun j i => hg i j)
  exact ⟨rev S T f fs fi hf,⟨v,vs,vi,fun i j => hv j i⟩⟩

theorem antichainClass {S T : Mat (Fin m) (Fin n)} (hr : rowRigid S) (hc : colRigid S) :
    ((∃ k,Path k S T) ∧ (∃ l,Path l T S)) ↔ axisPermutes S T := by
  constructor
  · rintro ⟨⟨k,p⟩,⟨l,q⟩⟩
    obtain ⟨f,fs,hf,fi⟩ := rigidRowsTracks hr (rowTracks p) (rowTracks q)
    obtain ⟨g,gs,hg,gi⟩ := rigidRowsTracks (S:=tr S) hc (rowTracks (trPath p)) (rowTracks (trPath q))
    exact ⟨⟨f,fs,fi,hf⟩,⟨g,gs,gi,fun i j => hg j i⟩⟩
  · intro h; exact ⟨⟨1,independentStep h⟩,⟨1,independentStep (inverseAxis h)⟩⟩

end Shuffle
#print axioms Shuffle.antichainClass


namespace Shuffle
variable {R C : Type}
def rowIdeal (S : Mat R C) (Y : C → Prop) : Prop := ∃ i,∀ j,Y j → S i j
theorem idealTracks {S T : Mat R C} (h : ∀ Y,rowIdeal S Y → rowIdeal T Y) :
    ∃ f : R → R, ∀ i j,S i j → T (f i) j := by
  classical
  have q (i : R) := h (S i) ⟨i,fun _ v => v⟩
  exact ⟨fun i => Classical.choose (q i),fun i => Classical.choose_spec (q i)⟩

theorem rigidIdealClass {S T : Mat (Fin m) (Fin n)} (hr : rowRigid S) (hc : colRigid S)
    (er : rowIdeal S=rowIdeal T) (ec : rowIdeal (tr S)=rowIdeal (tr T)) :
    axisPermutes S T := by
  obtain ⟨f,fs,hf,fi⟩ := rigidRowsTracks hr
    (idealTracks (fun Y h => er ▸ h)) (idealTracks (fun Y h => er.symm ▸ h))
  obtain ⟨g,gs,hg,gi⟩ := rigidRowsTracks (S:=tr S) hc
    (idealTracks (fun Y h => ec ▸ h)) (idealTracks (fun Y h => ec.symm ▸ h))
  exact ⟨⟨f,fs,fi,hf⟩,⟨g,gs,gi,fun i j => hg j i⟩⟩

end Shuffle
#print axioms Shuffle.rigidIdealClass
namespace Shuffle
variable {R C : Type}

def safe (f : R → R) (g : C → C) (T : Mat R C) : Mat R C :=
  fun i j => T (f i) j ∧ T i (g j)

theorem safeAdjunction (f : R → R) (g : C → C) (S T : Mat R C) :
    Sub (step f g S) T ↔ Sub S (safe f g T) := by
  constructor
  · intro h i j e; exact ⟨h _ _ (Or.inl ⟨i,e,rfl⟩),h _ _ (Or.inr ⟨j,e,rfl⟩)⟩
  · intro h i j e
    rcases e with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
    · exact (h _ _ hx).1
    · exact (h _ _ hy).2

theorem safeTest (f : R → R) (g : C → C) (T : Mat R C) (r : R) (c : C) :
    (∃ S, Legal S r c ∧ step f g S=T) ↔
    (Legal (safe f g T) r c ∧ step f g (safe f g T)=T) := by
  constructor
  · rintro ⟨S,⟨⟨j,hj⟩,⟨i,hi⟩⟩,e⟩
    have sub := (safeAdjunction f g S T).mp (fun i j h => e ▸ h)
    have upper := (safeAdjunction f g (safe f g T) T).mpr (fun _ _ h => h)
    refine ⟨⟨⟨j,sub _ _ hj⟩,⟨i,sub _ _ hi⟩⟩,?_⟩
    funext i j; apply propext
    exact ⟨upper i j,fun ht => stepMono f g sub i j (e.symm ▸ ht)⟩
  · intro h; exact ⟨_,h⟩

theorem rigidFix {S : Mat R C} (hr : rowRigid S) (hc : colRigid S)
    (f : R → R) (g : C → C) (h : Sub (step f g S) S) : f=id ∧ g=id := by
  exact ⟨funext (fun i => (hr i _ (fun j v => h _ _ (Or.inl ⟨i,v,rfl⟩))).symm),
    funext (fun j => (hc j _ (fun i v => h _ _ (Or.inr ⟨j,v,rfl⟩))).symm)⟩

end Shuffle
#print axioms Shuffle.safeTest
#print axioms Shuffle.rigidFix
namespace Shuffle
variable {R C : Type}

def twoCellsPerRow (T : Mat R C) : Prop :=
  ∀ i, ∃ j l, j≠l ∧ T i j ∧ T i l

theorem coreDescent {T : Mat (Fin m) (Fin n)} (r : Fin m) (c : Fin n)
    (hr : rowRigid T) (hc : colRigid T) (dr : twoCellsPerRow T) (dc : twoCellsPerRow (tr T))
    (f : Fin m → Fin m) (g : Fin n → Fin n) (nontriv : f≠id ∨ g≠id)
    (feasible : Legal (safe f g T) r c ∧ step f g (safe f g T)=T) :
    ∃ P, Legal P r c ∧ step f g P=T ∧
      (rowIdeal P≠rowIdeal T ∨ rowIdeal (tr P)≠rowIdeal (tr T)) := by
  classical
  let A := safe f g T
  have legal : Legal A r c := feasible.1
  have stepEq : step f g A=T := feasible.2
  by_cases er : rowIdeal A=rowIdeal T
  case neg => exact ⟨A,legal,stepEq,Or.inl er⟩
  by_cases ec : rowIdeal (tr A)=rowIdeal (tr T)
  case neg => exact ⟨A,legal,stepEq,Or.inr ec⟩
  have h := inverseAxis (rigidIdealClass hr hc er.symm ec.symm)
  obtain ⟨⟨u,us,ui,hu⟩,⟨v,vs,vi,hv⟩⟩ := h
  have eu (i) : u i=f i := hr _ _ (fun j h => ((hu i j).mpr h : A i j).1)
  have ev (j) : v j=g j := hc _ _ (fun i h => ((hv i j).mpr h : A i j).2)
  have uf : u=f := funext eu
  have vg : v=g := funext ev
  subst u; subst v
  have ar : rowRigid A := by
    intro i x h; exact ui _ _ (hr _ _ (fun j hj => (hu x j).mp (h _ ((hu i j).mpr hj))))
  have manyR : twoCellsPerRow A := by
    intro i; obtain ⟨j,l,ne,hj,hl⟩ := dr (f i)
    exact ⟨j,l,ne,(hu i j).mpr hj,(hu i l).mpr hl⟩
  have manyC : twoCellsPerRow (tr A) := by
    intro j; obtain ⟨i,k,ne,hi,hk⟩ := dc (g j)
    exact ⟨i,k,ne,(hv i j).mpr hi,(hv k j).mpr hk⟩
  have moved : ∃ i j,A i j ∧ ¬(f i=i ∧ g j=j) := by
    apply Classical.byContradiction; intro no
    have imm (i j) (a : A i j) : f i=i ∧ g j=j :=
      Classical.byContradiction (fun q => no ⟨i,j,a,q⟩)
    have ff : f=id := by
      funext i; obtain ⟨j,_,_,hj,_⟩ := manyR i; exact (imm i j hj).1
    have gg : g=id := by
      funext j; obtain ⟨i,_,_,hi,_⟩ := manyC j; exact (imm i j hi).2
    exact nontriv.elim (fun h => h ff) (fun h => h gg)
  obtain ⟨a,b,hab,hm⟩ := moved
  let P : Mat (Fin m) (Fin n) := fun i j => A i j ∧ ¬(i=a ∧ j=b)
  have lp : Legal P r c := by
    constructor
    · obtain ⟨j,l,ne,hj,hl⟩ := manyR r
      by_cases e : j=b
      · exact ⟨l,hl,fun h => ne (e.trans h.2.symm)⟩
      · exact ⟨j,hj,fun h => e h.2⟩
    · obtain ⟨i,k,ne,hi,hk⟩ := manyC c
      by_cases e : i=a
      · exact ⟨k,hk,fun h => ne (e.trans h.1.symm)⟩
      · exact ⟨i,hi,fun h => e h.1⟩
  have ep : step f g P=T := by
    funext i j; apply propext; constructor
    · intro x; exact stepEq ▸ stepMono f g (fun _ _ h => h.1 : Sub P A) i j x
    · intro ht; obtain ⟨x,ex⟩ := us i; obtain ⟨y,ey⟩ := vs j
      have rr : A x j := (hu x j).mpr (ex.symm ▸ ht)
      have cc : A i y := (hv i y).mpr (ey.symm ▸ ht)
      by_cases h : x=a ∧ j=b
      · refine Or.inr ⟨y,⟨cc,?_⟩,ey⟩; rintro ⟨rfl,rfl⟩
        exact hm ⟨h.1 ▸ ex,h.2 ▸ ey⟩
      · exact Or.inl ⟨x,⟨rr,h⟩,ex⟩
  refine ⟨P,lp,ep,Or.inl ?_⟩
  intro eq
  have ix : rowIdeal A (A a) := ⟨a,fun _ h => h⟩
  have iy : rowIdeal P (A a) := eq.symm ▸ (er ▸ ix : rowIdeal T (A a))
  obtain ⟨i,hi⟩ := iy
  have e := ar a i (fun j hj => (hi j hj).1)
  exact (hi b hab).2 ⟨e.symm,rfl⟩

end Shuffle
#print axioms Shuffle.coreDescent

