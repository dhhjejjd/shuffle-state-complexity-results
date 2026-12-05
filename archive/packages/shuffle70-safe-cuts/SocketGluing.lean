import SafeCuts

namespace SafeCuts
variable {C D T : Type*}

theorem realize_sockets (tag next : C → T) (owner : D → C) (req : D → T)
    (pairings : ∀ p : T × T,
      Nonempty ({c // (tag c,next c) = p} ≃ {d // (req d,tag (owner d)) = p})) :
    ∃ g : C → C, (∀ c, tag (g c) = next c) ∧
      ∀ j a, (∃ b, g b = j ∧ tag b = a) ↔ (∃ d, owner d = j ∧ req d = a) := by
  classical
  let E := fun p => Classical.choice (pairings p)
  let move := fun c => (E (tag c,next c) ⟨c,rfl⟩).val
  have typed : ∀ c, (req (move c),tag (owner (move c))) = (tag c,next c) :=
    fun c => (E (tag c,next c) ⟨c,rfl⟩).property
  have onto : Function.Surjective move := by
    intro d
    let p := (req d,tag (owner d))
    obtain ⟨⟨c,hc⟩,eq⟩ := (E p).surjective ⟨d,rfl⟩
    refine ⟨c,?_⟩
    dsimp [move]
    have aux : ∀ (q : T × T) (h : (tag c,next c) = q),
        (E q ⟨c,h⟩).val = (E (tag c,next c) ⟨c,rfl⟩).val := by
      rintro _ rfl
      rfl
    exact (aux p hc).symm.trans (congrArg Subtype.val eq)
  refine ⟨fun c => owner (move c),fun c => congrArg Prod.snd (typed c),?_⟩
  intro j a
  constructor
  · rintro ⟨b,e,h⟩
    exact ⟨move b,e,(congrArg Prod.fst (typed b)).trans h⟩
  · rintro ⟨d,e,h⟩
    obtain ⟨b,hb⟩ := onto d
    exact ⟨b,(congrArg owner hb).trans e,
      (congrArg Prod.fst (typed b)).symm.trans ((congrArg req hb).trans h)⟩

theorem sockets_of_counts [Fintype C] [Fintype D] [DecidableEq T]
    (tag next : C → T) (owner : D → C) (req : D → T)
    (balance : ∀ p : T × T, Fintype.card {c // (tag c,next c) = p} =
      Fintype.card {d // (req d,tag (owner d)) = p}) :
    ∃ g : C → C, (∀ c, tag (g c) = next c) ∧
      ∀ j a, (∃ b, g b = j ∧ tag b = a) ↔ (∃ d, owner d = j ∧ req d = a) :=
  realize_sockets tag next owner req (fun p => ⟨Fintype.equivOfCardEq (balance p)⟩)

#print axioms sockets_of_counts

theorem exact_of_socket_counts {R : Type*} [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq T] (f : R → R) (K : R → Finset C)
    (tag next : C → T) (owner : D → C) (req : D → T) (col : T → R → Prop)
    (types : ∀ i c, c ∈ K i ↔ col (tag c) i)
    (balance : ∀ p : T × T, Fintype.card {c // (tag c,next c) = p} =
      Fintype.card {d // (req d,tag (owner d)) = p})
    (localCover : ∀ i j, j ∈ K i →
      (∃ a, f a = i ∧ col (next j) a) ∨ (∃ d, owner d = j ∧ col (req d) (f i))) :
    ∃ g P, ∀ i j, j ∈ K i ↔ Step f g P i j := by
  obtain ⟨g,go,back⟩ := sockets_of_counts tag next owner req balance
  refine ⟨g,(column_star f g K).2 ?_⟩
  intro i j hj
  rcases localCover i j hj with ⟨a,e,h⟩|⟨d,e,h⟩
  · exact Or.inl ⟨a,e,(types _ _).2 ((go j).symm ▸ h)⟩
  · obtain ⟨b,p,q⟩ := (back j (req d)).2 ⟨d,e,rfl⟩
    exact Or.inr ⟨b,p,(types _ _).2 (q.symm ▸ h)⟩

#print axioms exact_of_socket_counts

theorem socket_iff {R : Type*} [Fintype C] [DecidableEq C] [DecidableEq T]
    (f : R → R) (K : R → Finset C) (tag : C → T) (col : T → R → Prop)
    (types : ∀ i c, c ∈ K i ↔ col (tag c) i) :
    (∃ g P, ∀ i j, j ∈ K i ↔ Step f g P i j) ↔
    ∃ (next : C → T) (owner : C → C) (req : C → T),
      (∀ p : T × T, Fintype.card {c // (tag c,next c) = p} =
        Fintype.card {d // (req d,tag (owner d)) = p}) ∧
      (∀ i j, j ∈ K i → (∃ a, f a = i ∧ col (next j) a) ∨
        (∃ d, owner d = j ∧ col (req d) (f i))) := by
  constructor
  · rintro ⟨g,P,h⟩
    refine ⟨fun j => tag (g j),g,tag,fun _ => rfl,?_⟩
    intro i j hj
    rcases (column_star f g K).1 ⟨P,h⟩ i j hj with ⟨a,e,w⟩|⟨b,e,w⟩
    · exact Or.inl ⟨a,e,(types _ _).1 w⟩
    · exact Or.inr ⟨b,e,(types _ _).1 w⟩
  · rintro ⟨next,owner,req,b,c⟩
    exact exact_of_socket_counts f K tag next owner req col types b c

#print axioms socket_iff
end SafeCuts
