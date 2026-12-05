import Mathlib.Tactic
namespace ShuffleDesign

variable {C : Type*} [DecidableEq C]

-- If the two original blocks and their images have the same pairwise
-- intersection size, local bijectivity glues across their union.
theorem glue (v : C → C) (A B : Finset C)
    (hi : (A.image v).card = A.card) (hj : (B.image v).card = B.card)
    (overlap : ((A.image v) ∩ (B.image v)).card = (A ∩ B).card) :
    Set.InjOn v (↑(A ∪ B) : Set C) := by
  apply Finset.card_image_iff.mp
  rw [Finset.image_union]
  have h₁ := Finset.card_union_add_card_inter (A.image v) (B.image v)
  have h₂ := Finset.card_union_add_card_inter A B
  omega

end ShuffleDesign

