import Std

namespace ShufflePaired
def step (u : R → R) (v : C → C) (P : R → C → Prop) (i : R) (j : C) :=
  (∃ a, P a j ∧ u a = i) ∨ (∃ b, P i b ∧ v b = j)

-- Exact test for any pair of permutation branches; the symbols s and t
-- are the inverse functions of u and v, respectively.
theorem neighbor_iff (T : R → C → Prop) (u s : R → R) (v t : C → C)
    (us : ∀ i, u (s i) = i) (su : ∀ i, s (u i) = i)
    (vt : ∀ j, v (t j) = j) (tv : ∀ j, t (v j) = j) :
    (∃ P, step u v P = T) ↔
      ∀ i j, T i j → T (s i) (v j) ∨ T (u i) (t j) := by
  constructor
  · rintro ⟨P,e⟩ i j h
    have hs : step u v P i j := e.symm ▸ h
    rcases hs with ⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩
    · rw [su]
      exact Or.inl (e ▸ Or.inr ⟨j,ha,rfl⟩)
    · rw [tv]
      exact Or.inr (e ▸ Or.inl ⟨i,hb,rfl⟩)
  · intro neigh
    refine ⟨fun i j => T (u i) j ∧ T i (v j), ?_⟩
    funext i j
    apply propext
    constructor
    · rintro (⟨a,h,rfl⟩ | ⟨b,h,rfl⟩)
      · exact h.1
      · exact h.2
    · intro h
      rcases neigh i j h with hl | hr
      · exact Or.inl ⟨s i, ⟨(us i).symm ▸ h, hl⟩, us i⟩
      · exact Or.inr ⟨t j, ⟨hr, (vt j).symm ▸ h⟩, vt j⟩
end ShufflePaired
