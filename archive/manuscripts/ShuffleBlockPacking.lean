import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

namespace ShuffleBlockPacking
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Disjoint tests for bounded arity and incidence, counting the chosen
test only once even if it has several coordinates. -/
theorem packBlocks (r k : ℕ) (s : Finset α) (block : α → Finset β)
    (arity : ∀ a ∈ s, 0 < (block a).card ∧ (block a).card ≤ r)
    (incidence : ∀ b, (s.filter (fun a => b ∈ block a)).card ≤ k+1) :
    ∃ t ⊆ s, s.card ≤ (1+r*k)*t.card ∧
      ∀ a ∈ t,∀ b ∈ t,a≠b → Disjoint (block a) (block b) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s=∅
    · subst s; exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let hits := (block a).biUnion (fun b => s.filter (fun x => b ∈ block x))
    let others (b : β) := (s.filter (fun x => b ∈ block x)).erase a
    have per (b : β) (hb : b ∈ block a) : (others b).card ≤ k := by
      have mem : a ∈ s.filter (fun x => b ∈ block x) := Finset.mem_filter.mpr ⟨ha,hb⟩
      have h := incidence b
      dsimp [others]; rw [Finset.card_erase_of_mem mem]; omega
    have incl : hits ⊆ insert a ((block a).biUnion others) := by
      intro x hx
      by_cases eq : x=a
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · obtain ⟨b,hb,hx⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨b,hb,Finset.mem_erase.mpr ⟨eq,hx⟩⟩))
    have count : ((block a).biUnion others).card ≤ r*k := calc
      _ ≤ ∑ b ∈ block a,(others b).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ block a,k := Finset.sum_le_sum per
      _ ≤ _ := by simpa using Nat.mul_le_mul_right k (arity a ha).2
    have bound : hits.card ≤ 1+r*k := by
      have h1 := Finset.card_le_card incl
      have h2 := Finset.card_insert_le a ((block a).biUnion others); omega
    have selfHit : a ∈ hits := by
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (arity a ha).1
      exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨ha,hb⟩⟩
    let rest := s \ hits
    have sub : rest ⊆ s := Finset.sdiff_subset
    have notIn : a ∉ rest := fun h => (Finset.mem_sdiff.mp h).2 selfHit
    have strict : rest ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,fun e => notIn (e.symm ▸ ha)⟩
    have incidRest (b : β) : (rest.filter (fun x => b ∈ block x)).card ≤ k+1 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ sub)) (incidence b)
    obtain ⟨t,ht,sz,dis⟩ := ih rest strict (fun x hx => arity x (sub hx)) incidRest
    have at' : a ∉ t := fun h => notIn (ht h)
    have account : rest.card+(s ∩ hits).card=s.card := Finset.card_sdiff_add_card_inter _ _
    have hb : (s ∩ hits).card ≤ 1+r*k := le_trans (Finset.card_le_card Finset.inter_subset_right) bound
    have sep (x) (hx : x ∈ t) : Disjoint (block a) (block x) := by
      apply Finset.disjoint_left.mpr; intro b hba hbx
      exact (Finset.mem_sdiff.mp (ht hx)).2
        (Finset.mem_biUnion.mpr ⟨b,hba,Finset.mem_filter.mpr ⟨sub (ht hx),hbx⟩⟩)
    refine ⟨insert a t,Finset.insert_subset ha (fun x hx => sub (ht hx)),?_,?_⟩
    · rw [Finset.card_insert_of_notMem at',Nat.mul_succ]; omega
    · intro x hx y hy ne
      rcases Finset.mem_insert.mp hx with rfl|hxt
      · rcases Finset.mem_insert.mp hy with rfl|hy
        · exact False.elim (ne rfl)
        · exact sep _ hy
      · rcases Finset.mem_insert.mp hy with rfl|hy
        · exact (sep _ hxt).symm
        · exact dis _ hxt _ hy ne

theorem packSeven (s : Finset α) (block : α → Finset β)
    (arity : ∀ a ∈ s,0 < (block a).card ∧ (block a).card ≤ 3)
    (incidence : ∀ b,(s.filter (fun a => b ∈ block a)).card ≤ 3) :
    ∃ t ⊆ s,s.card ≤ 7*t.card ∧ ∀ a ∈ t,∀ b ∈ t,a≠b → Disjoint (block a) (block b) :=
  packBlocks 3 2 s block arity incidence

end ShuffleBlockPacking
#print axioms ShuffleBlockPacking.packBlocks
#print axioms ShuffleBlockPacking.packSeven
