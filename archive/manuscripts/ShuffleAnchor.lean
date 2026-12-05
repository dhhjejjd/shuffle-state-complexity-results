import Std
namespace ShuffleAnchor
-- On a fixed column, membership of a moved row needs a different neighbor
-- in its row permutation cycle. F contains already fixed rows.
theorem force (f s : R → R) (left : ∀ x, s (f x) = x)
    (right : ∀ x, f (s x) = x) (F Y : R → Prop) (i : R)
    (old : ∀ x, F x → f x = x) (single : ∀ x, Y x → F x ∨ x = i)
    (neighbor : Y (f i) ∨ Y (s i)) : f i = i := by
  rcases neighbor with h | h
  · rcases single _ h with fixed | eq
    · have e := congrArg s (old _ fixed)
      simpa only [left] using e
    · exact eq
  · rcases single _ h with fixed | eq
    · have e := old _ fixed
      rw [right] at e
      exact (congrArg f e).trans (right i)
    · exact (congrArg f eq).symm.trans (right i)
end ShuffleAnchor
