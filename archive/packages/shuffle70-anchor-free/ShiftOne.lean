import FamilyCells
namespace ShiftOne
open FamilyCuts SafeCuts
def σ (i : L) : L := i + 1
def prv (i : L) : L := i - 1
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private theorem inv (i : L) : prv (σ i) = i := by simp [prv,σ]
private theorem separating : ∀ j k : L, ∃ i : L,
    bit false i j = true ∧ bit false (prv i) k = false := by decide +kernel
private theorem window : ∀ b k : L, ∃ i : L, bit false i 25 = true ∧
    bit false (prv i) k = false ∧ bit false (σ i) b = false := by decide +kernel

theorem impossible (g : L → L) :
    ¬ ∃ P, ∀ i j, j ∈ K false i ↔ Step σ g P i j := by
  intro letter
  have cover := (column_star σ g _).1 letter
  have sur : Function.Surjective g := by
    intro j
    obtain ⟨i,one,no⟩ := separating j (g j)
    rcases cover i j (by simpa [K] using one) with ⟨a,e,p⟩|⟨b,e,_⟩
    · subst i
      simp [inv] at no
      simp [K,no] at p
    · exact ⟨b,e⟩
  obtain ⟨b,hb⟩ := sur 25
  have inj := (Finite.injective_iff_surjective).2 sur
  obtain ⟨i,one,no,absent⟩ := window b (g 25)
  rcases cover i 25 (by simpa [K] using one) with ⟨a,e,p⟩|⟨c,e,p⟩
  · subst i
    simp [inv] at no
    simp [K,no] at p
  · have same := inj (e.trans hb.symm)
    subst c
    simp [K,absent] at p
#print axioms impossible
end ShiftOne
