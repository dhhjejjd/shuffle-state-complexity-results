import CandidateCell

namespace FamilyCuts
open SafeCuts Finset
abbrev L := Fin 70
structure Rec where
  axis : Bool
  pairs : List (L × L)
  a : L
  i : L
  d : L
  j : L
def bit (axis : Bool) (i j : L) :=
  if axis then (CandidateCell.masks[j.val]!).testBit i.val
  else (CandidateCell.masks[i.val]!).testBit j.val
def K (axis : Bool) (i : L) : Finset L := univ.filter (fun j => bit axis i j)
def link (r : Rec) (j k : L) := r.pairs.all (fun p => bit r.axis p.1 j == bit r.axis p.2 k)
def test (r : Rec) := bit r.axis r.i r.j && (List.finRange 70).all (fun k =>
  !(link r r.j k && bit r.axis r.a k || link r k r.j && bit r.axis r.d k))
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem degree : ∀ axis i, (K axis i).card = 33 := by decide +kernel
theorem excludes (r : Rec) (pass : test r = true) (f g : L → L)
    (par : ∀ p ∈ r.pairs, f p.2 = p.1) (miss : ∀ p ∈ r.pairs, ∀ x, f x ≠ p.2)
    (inj : Function.Injective g) (single : ∀ a, f a = r.i → a = r.a)
    (next : f r.i = r.d) : ¬ ∃ P, ∀ i j, j ∈ K r.axis i ↔ Step f g P i j := by
  rintro ⟨P,h⟩
  have compat (j : L) : link r j (g j) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have de : (K r.axis p.2).card = (K r.axis (f p.2)).card := by rw [degree,degree]
    have rel := anchor_rel f g P (K r.axis) p.2 h (miss p hp) de inj j
    rw [par p hp] at rel
    simpa [K] using (Bool.eq_iff_iff.mpr (by simpa [K] using rel) :
      bit r.axis p.1 j = bit r.axis p.2 (g j))
  have hh := Bool.and_eq_true_iff.mp pass
  have occ : r.j ∈ K r.axis r.i := by simpa [K] using hh.1
  have forbid (k : L) := List.all_eq_true.mp hh.2 k (List.mem_finRange k)
  rcases (column_star f g _).1 ⟨P,h⟩ _ _ occ with ⟨a,e,v⟩|⟨b,e,v⟩
  · rw [single a e] at v
    have bv : bit r.axis r.a (g r.j) = true := by simpa [K] using v
    simpa [compat r.j,bv] using forbid (g r.j)
  · rw [next] at v
    have bv : bit r.axis r.d b = true := by simpa [K] using v
    have cc := compat b
    rw [e] at cc
    simpa [cc,bv] using forbid b

