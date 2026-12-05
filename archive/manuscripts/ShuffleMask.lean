import Mathlib.Tactic
namespace ShuffleMask

def total (s : List Bool) (F : List Bool → ℕ) : ℕ :=
  match s with
  | [] => F []
  | _ :: tail => total tail (fun x => F (false :: x)) + total tail (fun x => F (true :: x))

def kept (s : List Bool) (F : List Bool → ℕ) : ℕ :=
  match s with
  | [] => F []
  | b :: tail => kept tail (fun x => F (false :: x)) +
      if b then 0 else kept tail (fun x => F (true :: x))

def increasing (s : List Bool) (F : List Bool → ℕ) : Prop :=
  match s with
  | [] => True
  | _ :: tail => (∀ x, F (false :: x) ≤ F (true :: x)) ∧
      increasing tail (fun x => F (false :: x)) ∧ increasing tail (fun x => F (true :: x))

theorem total_le (s : List Bool) (F G : List Bool → ℕ) (h : ∀ x, F x ≤ G x) :
    total s F ≤ total s G := by
  induction s generalizing F G with
  | nil => exact h []
  | cons b s ih => exact Nat.add_le_add (ih _ _ (fun x => h (false::x))) (ih _ _ (fun x => h (true::x)))

theorem forced_zero (s : List Bool) (F : List Bool → ℕ) (h : increasing s F) :
    2^(s.count true) * kept s F ≤ total s F := by
  induction s generalizing F with
  | nil => simp [kept,total]
  | cons b s ih =>
    obtain ⟨hm,h0,h1⟩ := h
    have left := ih _ h0
    have right := ih _ h1
    have comparison := total_le s _ _ hm
    cases b
    · simpa [kept,total,List.count_cons,Nat.mul_add] using Nat.add_le_add left right
    · simp [kept,total,List.count_cons,pow_succ] at *
      nlinarith
end ShuffleMask
