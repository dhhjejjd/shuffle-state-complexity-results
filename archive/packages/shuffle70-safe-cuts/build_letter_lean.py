from pathlib import Path
import json
home=Path(__file__).resolve().parent
data=json.loads((home/'boundary-letter.json').read_text())
s='''import FamilyCells
namespace BoundaryExample
open FamilyCuts SafeCuts Finset
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
'''
for n in ['f','g']:
    vals=data[n]
    s+=f'private def {n}tab : Array L := #'+str(vals)+'\n'
    s+=f'def {n} (i : L) := {n}tab[i.val]!\n'
    inv=[[i for i,v in enumerate(vals) if v==j] for j in range(70)]
    s+=f'private def {n}inv : Array (List L) := #'+str(inv)+'\n'
    s+=f'def {n}pre (i : L) := {n}inv[i.val]!\n'
    s+=f'private theorem {n}_pre : ∀ a i, a ∈ {n}pre i ↔ {n} a = i := by decide +kernel\n'
s+='''
def H : List L := [29,42,31,54,57]
def X : List L := [20,21,49,61,68]
theorem missing_rows : ∀ i, (∀ a, f a ≠ i) ↔ i ∈ H := by decide +kernel
theorem missing_columns : ∀ j, (∀ b, g b ≠ j) ↔ j = 6 := by decide +kernel
theorem row_band : H.map f = X := by decide +kernel
theorem column_parent : g 6 = 14 := by decide +kernel
theorem saturation : (∀ i ∈ H, (K false (f i)).image g = K false i) ∧
    (univ.filter (fun i : L => bit false i (g 6))).image f =
    univ.filter (fun i : L => bit false i 6) := by decide +kernel
theorem move_all : ∀ i, f i ≠ i ∧ g i ≠ i := by decide +kernel
theorem nonidempotent : f (f 0) ≠ f 0 ∧ g (g 0) ≠ g 0 := by decide +kernel
def hit (i j : L) : Bool :=
  (fpre i).any (fun a => bit false a (g j)) || (gpre j).any (fun b => bit false (f i) b)
theorem hit_iff (i j : L) : hit i j = true ↔
    (∃ a, f a = i ∧ g j ∈ K false a) ∨ (∃ b, g b = j ∧ b ∈ K false (f i)) := by
  simp [hit,List.any_eq_true,f_pre,g_pre,K]
def gap (i j : L) := bit false i j && !hit i j
theorem gap_iff (i j : L) : gap i j = true ↔ j ∈ K false i ∧
    ¬ ((∃ a, f a = i ∧ g j ∈ K false a) ∨ (∃ b, g b = j ∧ b ∈ K false (f i))) := by
  simp only [← hit_iff, gap, Bool.and_eq_true_iff]
  simp [K]
theorem exact_deficit :
    ((List.finRange 70).map (fun i => ((List.finRange 70).filter (gap i)).length)).sum = 562 :=
  by decide +kernel
theorem all_gaps_in_core : ∀ i j, gap i j = true →
    i ∉ H ∧ i ∉ X ∧ j ≠ 6 ∧ j ≠ 14 := by decide +kernel
theorem named_gaps : gap 0 0 = true ∧ gap 0 4 = true := by decide +kernel
theorem no_predecessor_for_this_letter :
    ¬ ∃ P, ∀ i j, j ∈ K false i ↔ Step f g P i j := by
  intro he
  have w := (gap_iff 0 0).1 named_gaps.1
  exact w.2 ((column_star f g _).1 he _ _ w.1)
#print axioms gap_iff
#print axioms saturation
#print axioms exact_deficit
#print axioms all_gaps_in_core
#print axioms no_predecessor_for_this_letter
end BoundaryExample
'''
(home/'BoundaryLetter.lean').write_text(s,encoding='utf8')
