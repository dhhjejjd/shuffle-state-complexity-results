import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

namespace ShuffleFiniteCount
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A finite family of at most three-coordinate tests of incidence at most
three has a disjoint subfamily with at least one ninth of its size. -/
theorem packNine (s : Finset α) (block : α → Finset β)
    (arity : ∀ a ∈ s, 0 < (block a).card ∧ (block a).card ≤ 3)
    (incidence : ∀ b, (s.filter (fun a => b ∈ block a)).card ≤ 3) :
    ∃ t ⊆ s, s.card ≤ 9*t.card ∧
      ∀ a ∈ t,∀ b ∈ t,a≠b → Disjoint (block a) (block b) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s=∅
    · subst s; exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let hits := (block a).biUnion (fun b => s.filter (fun x => b ∈ block x))
    have bound : hits.card ≤ 9 := calc
      hits.card ≤ ∑ b ∈ block a,(s.filter (fun x => b ∈ block x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ block a,3 := Finset.sum_le_sum (fun b _ => incidence b)
      _ ≤ 9 := by simpa using (show (block a).card * 3 ≤ 9 by have := (arity a ha).2; omega)
    have selfHit : a ∈ hits := by
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (arity a ha).1
      exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨ha,hb⟩⟩
    let rest := s \ hits
    have sub : rest ⊆ s := Finset.sdiff_subset
    have notIn : a ∉ rest := fun h => (Finset.mem_sdiff.mp h).2 selfHit
    have strict : rest ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,fun e => notIn (e.symm ▸ ha)⟩
    have incidRest (b : β) : (rest.filter (fun x => b ∈ block x)).card ≤ 3 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ sub)) (incidence b)
    obtain ⟨t,ht,sz,dis⟩ := ih rest strict (fun x hx => arity x (sub hx)) incidRest
    have at' : a ∉ t := fun h => notIn (ht h)
    have account : rest.card+(s ∩ hits).card=s.card := Finset.card_sdiff_add_card_inter _ _
    have hb : (s ∩ hits).card ≤ 9 := le_trans (Finset.card_le_card Finset.inter_subset_right) bound
    have sep (x) (hx : x ∈ t) : Disjoint (block a) (block x) := by
      apply Finset.disjoint_left.mpr; intro b hba hbx
      exact (Finset.mem_sdiff.mp (ht hx)).2
        (Finset.mem_biUnion.mpr ⟨b,hba,Finset.mem_filter.mpr ⟨sub (ht hx),hbx⟩⟩)
    refine ⟨insert a t,Finset.insert_subset ha (fun x hx => sub (ht hx)),?_,?_⟩
    · rw [Finset.card_insert_of_notMem at']; omega
    · intro x hx y hy ne
      rcases Finset.mem_insert.mp hx with rfl|hxt
      · rcases Finset.mem_insert.mp hy with rfl|hy
        · exact False.elim (ne rfl)
        · exact sep _ hy
      · rcases Finset.mem_insert.mp hy with rfl|hy
        · exact (sep _ hxt).symm
        · exact dis _ hxt _ hy ne

section Fibers
variable [Fintype α]
def fiber (u : α → α) (i : α) := Finset.univ.filter (fun x => u x=i)

theorem badFiberCount (u : α → α) :
    (Finset.univ.filter (fun i => (fiber u i).card≠1 ∨ (fiber u (u i)).card≠1)).card
    ≤ 4*(Finset.univ.filter (fun i => (fiber u i).card=0)).card := by
  classical
  let Z := Finset.univ.filter (fun i => (fiber u i).card=0)
  let O := Finset.univ.filter (fun i => (fiber u i).card=1)
  let H := Finset.univ.filter (fun i => 2≤(fiber u i).card)
  let F := Finset.univ.filter (fun i => u i ∈ H)
  have prePos (i) : 0 < (fiber u (u i)).card :=
    Finset.card_pos.mpr ⟨i,by simp [fiber]⟩
  have lower : 2*H.card ≤ F.card := calc
    2*H.card = ∑ _ ∈ H,2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ H,(fiber u i).card := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
    _ = F.card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
  have rangeOne : (Finset.univ.filter (fun i => u i ∈ O)).card=O.card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    calc
      _ = ∑ _ ∈ O,1 := Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
      _ = _ := by simp
  have partition1 : F.card+O.card=Fintype.card α := by
    rw [← rangeOne]
    have eq : Finset.univ.filter (fun i => ¬u i∈H)=Finset.univ.filter (fun i => u i∈O) := by
      ext i; simp [H,O]; have := prePos i; omega
    have h := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => u i∈H)
    simpa only [F,eq,Finset.card_univ] using h
  have partition2 : H.card+O.card+Z.card=Fintype.card α := by
    have h1 := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => (fiber u i).card=0)
    let nz := Finset.univ.filter (fun i => (fiber u i).card≠0)
    have h2 := Finset.card_filter_add_card_filter_not (s:=nz) (fun i => (fiber u i).card=1)
    have e1 : nz.filter (fun i => (fiber u i).card=1)=O := by ext i; simp only [nz,O,Finset.mem_filter,Finset.mem_univ,true_and]; omega
    have e2 : nz.filter (fun i => ¬(fiber u i).card=1)=H := by ext i; simp only [nz,H,Finset.mem_filter,Finset.mem_univ,true_and]; omega
    rw [e1,e2] at h2
    change Z.card+nz.card=Finset.univ.card at h1
    rw [Finset.card_univ] at h1; omega
  have sub : Finset.univ.filter (fun i => (fiber u i).card≠1 ∨ (fiber u (u i)).card≠1)
      ⊆ (Z ∪ H) ∪ F := by
    intro i hi; have h := (Finset.mem_filter.mp hi).2; have pos := prePos i
    simp only [Z,H,F,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]; omega
  calc
    _ ≤ ((Z ∪ H) ∪ F).card := Finset.card_le_card sub
    _ ≤ (Z ∪ H).card+F.card := Finset.card_union_le _ _
    _ ≤ 4*Z.card := by have h := Finset.card_union_le (s:=Z) (t:=H); omega

end Fibers
end ShuffleFiniteCount
#print axioms ShuffleFiniteCount.packNine
#print axioms ShuffleFiniteCount.badFiberCount




namespace ShuffleFiniteCount
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Each of three positions in a test is assigned by an injection.
Coincident positions within one test are allowed. -/
theorem packInjections (s : Finset α) (p q r : α → β)
    (hp : Set.InjOn p s) (hq : Set.InjOn q s) (hr : Set.InjOn r s) :
    ∃ t ⊆ s, s.card ≤ 9*t.card ∧ ∀ a ∈ t,∀ b ∈ t,a≠b →
        Disjoint ({p a,q a,r a} : Finset β) {p b,q b,r b} := by
  classical
  apply packNine
  · intro a _
    refine ⟨Finset.card_pos.mpr ⟨p a,by simp⟩,?_⟩
    have h := Finset.card_insert_le (p a) ({q a,r a} : Finset β)
    have h' := Finset.card_insert_le (q a) ({r a} : Finset β)
    simp only [Finset.card_singleton] at h'; omega
  · intro b
    have one (f : α → β) (hf : Set.InjOn f s) : (s.filter (fun x => b=f x)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,ex⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
      exact hf hx hy (ex.symm.trans ey)
    let A := s.filter (fun x => b=p x)
    let B := s.filter (fun x => b=q x)
    let C := s.filter (fun x => b=r x)
    have sub : s.filter (fun x => b ∈ ({p x,q x,r x} : Finset β)) ⊆ (A ∪ B) ∪ C := by
      intro x hx; simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hx
      simp only [A,B,C,Finset.mem_union,Finset.mem_filter]; grind
    have ha : A.card ≤ 1 := one p hp
    have hb : B.card ≤ 1 := one q hq
    have hc : C.card ≤ 1 := one r hr
    have h1 := Finset.card_union_le A B
    have h2 := Finset.card_union_le (A ∪ B) C
    have h3 := Finset.card_le_card sub
    omega

/-- Counting independent blocks by an exact product, as an inequality of
integers without division. The local spaces may have different sizes. -/
theorem forbiddenProduct {I : Type*} [Fintype I] [DecidableEq I]
    (X : I → Type*) [∀ i,Fintype (X i)] (bad : ∀ i,X i)
    [∀ i, DecidableEq (X i)] (cap : ∀ i,Fintype.card (X i)≤8) :
    Fintype.card {x : (i : I) → X i // ∀ i,x i ≠ bad i} * 8^(Fintype.card I)
       ≤ Fintype.card ((i : I) → X i) * 7^(Fintype.card I) := by
  classical
  have localCount (i) : Fintype.card {x : X i // x≠bad i}+1=Fintype.card (X i) := by
    have h := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (X i))) (fun x => x=bad i)
    have sing : (Finset.univ.filter (fun x : X i => x=bad i))={bad i} := by ext x; simp
    rw [sing,Finset.card_singleton] at h
    simpa [Fintype.card_subtype,add_comm] using h
  have localBound (i) : Fintype.card {x : X i // x≠bad i} * 8 ≤ Fintype.card (X i) * 7 := by
    have := localCount i; have := cap i; omega
  have E : {x : (i : I) → X i // ∀ i,x i ≠ bad i} ≃ ((i : I) → {x : X i // x≠bad i}) :=
    Equiv.subtypePiEquivPi (p:=fun i x => x ≠ bad i)
  rw [Fintype.card_congr E,Fintype.card_pi,Fintype.card_pi]
  have h := Finset.prod_le_prod' (s:=(Finset.univ : Finset I)) (fun i _ => localBound i)
  simpa [Finset.prod_mul_distrib] using h

end ShuffleFiniteCount
#print axioms ShuffleFiniteCount.packInjections
#print axioms ShuffleFiniteCount.forbiddenProduct

namespace ShuffleFiniteCount
open Finset
variable {α β : Type*} [DecidableEq α] [Fintype α]

/-- Fixed labels which also receive a moved label can at most double the
number of coordinates spoiled by the support of a transformation. -/
theorem spoiledFixed (v : α → α) :
    (Finset.univ.filter (fun j => v j ≠ j ∨ ∃ y,y≠j ∧ v y=j)).card ≤
      2*(Finset.univ.filter (fun j => v j≠j)).card := by
  classical
  let M := Finset.univ.filter (fun i => v i≠i)
  have sub : Finset.univ.filter (fun j => v j≠j ∨ ∃ y,y≠j ∧ v y=j) ⊆ M ∪ M.image v := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with h|⟨y,ne,ey⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => ne (eq.symm.trans ey)⟩,ey⟩)
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le M (M.image v)
  have h3 := Finset.card_image_le (s:=M) (f:=v)
  change _ ≤ 2*M.card; omega

theorem movedSmallFiber (u : α → α) (ne : u ≠ id) :
    ∃ i,u i≠i ∧ (fiber u i).card≤1 := by
  classical
  let M := Finset.univ.filter (fun i => u i≠i)
  have nonempty : M.Nonempty := by
    by_contra h; apply ne; funext i
    by_contra hi; exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  by_contra fail
  have two (i) (hi : i∈M) : 2≤(fiber u i).card := by
    by_contra lt; exact fail ⟨i,(Finset.mem_filter.mp hi).2,by omega⟩
  have sub : Finset.univ.filter (fun i => u i ∈ M) ⊆ M := by
    intro i hi; obtain ⟨_,hm⟩ := Finset.mem_filter.mp ((Finset.mem_filter.mp hi).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => hm (congrArg u e)⟩
  have bound : 2*M.card ≤ M.card := calc
    2*M.card = ∑ _ ∈ M,2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ M,(fiber u i).card := Finset.sum_le_sum two
    _ = _ := Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ _ := Finset.card_le_card sub
  have := Finset.card_pos.mpr nonempty; omega

/-- After exposing the image rows, the legal choices for each missing row
are arbitrary subsets of a fixed set, which may vary with the exposed data. -/
theorem exposedRows {E I C : Type*} [Fintype E] [Fintype I] [Fintype C]
    [DecidableEq E] [DecidableEq I] [DecidableEq C]
    (allowed : E → I → Finset C) (k : Nat) (cap : ∀ e i,(allowed e i).card ≤ k) :
    Fintype.card ((e : E) × ((i : I) → ↥((allowed e i).powerset))) ≤
      Fintype.card E * (2^k)^(Fintype.card I) := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : E,(2^k)^(Fintype.card I) := Finset.sum_le_sum (fun e _ => by
      rw [Fintype.card_pi]
      calc
        _ ≤ ∏ _ : I,2^k := Finset.prod_le_prod' (fun i _ => by
          rw [Fintype.card_coe,Finset.card_powerset]
          exact Nat.pow_le_pow_right (by decide) (cap e i))
        _ = _ := by simp)
    _ = _ := by simp

end ShuffleFiniteCount
#print axioms ShuffleFiniteCount.spoiledFixed
#print axioms ShuffleFiniteCount.movedSmallFiber
#print axioms ShuffleFiniteCount.exposedRows

namespace ShuffleFiniteCount
open Finset

/-- Finite exponential-moment/Markov counting with independent coordinates.
The right side is the exact total weight of all assignments. -/
theorem weightedMarkov {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (w : X → ℕ) (E : Finset (I → X)) (threshold : ℕ)
    (large : ∀ e ∈ E,threshold ≤ ∏ i,w (e i)) :
    E.card*threshold ≤ (∑ x,w x)^(Fintype.card I) := by
  classical
  calc
    _ = ∑ _ ∈ E,threshold := by simp
    _ ≤ ∑ e ∈ E, ∏ i,w (e i) := Finset.sum_le_sum large
    _ ≤ ∑ e : I → X, ∏ i,w (e i) := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := by rw [← Fintype.prod_sum (fun (_ : I) x => w x)]; simp

/-- The heavy-row estimate before substituting the cutoff. -/
theorem heavyRowCount {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) :
    (Finset.univ.filter (fun e : I → Bool => k ≤ (Finset.univ.filter (fun i => e i=true)).card)).card
       * 2^k ≤ 3^(Fintype.card I) := by
  classical
  let w (x : Bool) : ℕ := if x=true then 2 else 1
  have moment : (∑ x,w x)=3 := by decide +revert
  rw [← moment]
  apply weightedMarkov
  intro e he
  have count := (Finset.mem_filter.mp he).2
  have prod : (∏ i,w (e i))=2^(Finset.univ.filter (fun i => e i=true)).card := by
    simp [w,Finset.prod_ite]
  rw [prod]; exact Nat.pow_le_pow_right (by decide) count

/-- For a private pattern among eight equiprobable column restrictions,
bound the number of words with at most k occurrences. -/
theorem rarePatternCount {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) :
    (Finset.univ.filter (fun e : I → Fin 8 => (Finset.univ.filter (fun i => e i=0)).card ≤ k)).card
       * 2^(Fintype.card I-k) ≤ 15^(Fintype.card I) := by
  classical
  let w (x : Fin 8) : ℕ := if x≠0 then 2 else 1
  have moment : (∑ x,w x)=15 := by decide +revert
  rw [← moment]
  apply weightedMarkov
  intro e he
  have count := (Finset.mem_filter.mp he).2
  have both := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => e i=0)
  rw [Finset.card_univ] at both
  have prod : (∏ i,w (e i))=2^(Finset.univ.filter (fun i => e i≠0)).card := by
    simp [w,Finset.prod_ite]
  rw [prod]; apply Nat.pow_le_pow_right (by decide)
  change (Finset.univ.filter (fun i => e i=0)).card ≤ k at count
  change (Finset.univ.filter (fun i => e i=0)).card + (Finset.univ.filter (fun i => e i≠0)).card = Fintype.card I at both
  rw [← both]; exact Nat.sub_le_of_le_add (by omega)

end ShuffleFiniteCount
#print axioms ShuffleFiniteCount.heavyRowCount
#print axioms ShuffleFiniteCount.rarePatternCount

