import Std
namespace ShuffleSweep
-- Lift the two cyclic coordinates to integers. Starting at (r,c),
-- each step increases the row by one or decreases the column by one.
def path (r c : Int) : Nat → Int → Int → Prop
| 0, i, j => i = r ∧ j = c
| n+1, i, j => path r c n (i-1) j ∨ path r c n i (j+1)

theorem exact (r c i j : Int) (n : Nat) :
    path r c n i j ↔ ∃ b : Int, 0 ≤ b ∧ b ≤ n ∧ i = r+n-b ∧ j = c-b := by
  induction n generalizing i j with
  | zero =>
    simp only [path, Int.natCast_zero]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨0, by omega, by omega, by omega, by omega⟩
    · rintro ⟨b,h,k,e,f⟩; constructor <;> omega
  | succ n ih =>
    simp only [path,ih,Int.natCast_succ]
    constructor
    · rintro (⟨b,h,k,e,f⟩ | ⟨b,h,k,e,f⟩)
      · exact ⟨b,h,by omega,by omega,by omega⟩
      · exact ⟨b+1,by omega,by omega,by omega,by omega⟩
    · rintro ⟨b,h,k,e,f⟩
      by_cases le : b ≤ (n : Int)
      · exact Or.inl ⟨b,h,le,by omega,f⟩
      · exact Or.inr ⟨b-1,by omega,by omega,by omega,by omega⟩
end ShuffleSweep

