import Std
namespace ShuffleStar
def step (u : R → R) (v : C → C) (P : R → C → Prop) (i : R) (j : C) :=
  (∃ a, P a j ∧ u a = i) ∨ (∃ b, P i b ∧ v b = j)

theorem star_loop (T : R → C → Prop) (center : R) (leaf : R → Prop)
    [DecidablePred leaf] (contained : ∀ r, leaf r → ∀ j, T r j → T center j) :
    step (fun r => if leaf r then center else r) id T = T := by
  funext i j
  apply propext
  constructor
  · rintro (⟨a, ha, e⟩ | ⟨b, hb, e⟩)
    · by_cases h : leaf a
      · simp [h] at e
        exact e ▸ contained a h j ha
      · simp [h] at e
        exact e ▸ ha
    · exact e ▸ hb
  · intro h
    exact Or.inr ⟨j,h,rfl⟩
end ShuffleStar
