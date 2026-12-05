import Std

namespace ShuffleExposure
def step (u : R → R) (v : C → C) (P : R → C → Prop) (i : R) (j : C) :=
  (∃ a, P a j ∧ u a = i) ∨ (∃ b, P i b ∧ v b = j)

-- Revealing only the rows in I leaves the extra candidate set u(Iᶜ).
theorem missingColumn (u : R → R) (v : C → C) (P T : R → C → Prop)
    (eqn : step u v P = T) (I : R → Prop) (i : R) (j : C)
    (missing : ∀ b, v b ≠ j) (hit : T i j) :
    (∃ a, I a ∧ T a (v j) ∧ u a = i) ∨ (∃ a, ¬ I a ∧ u a = i) := by
  have src : step u v P i j := eqn.symm ▸ hit
  rcases src with ⟨a,pa,e⟩ | ⟨b,_,e⟩
  · by_cases h : I a
    · exact Or.inl ⟨a,h,eqn ▸ Or.inr ⟨j,pa,rfl⟩,e⟩
    · exact Or.inr ⟨a,h,e⟩
  · exact False.elim (missing b e)
end ShuffleExposure
