import FamilyCells
namespace BoundaryExample
open FamilyCuts SafeCuts Finset
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
private def ftab : Array L := #[1, 7, 0, 8, 9, 11, 14, 16, 2, 19, 4, 5, 20, 21, 6, 25, 26, 28, 10, 12, 13, 35, 43, 15, 44, 17, 18, 45, 46, 20, 22, 49, 23, 47, 48, 49, 24, 51, 27, 30, 52, 32, 21, 33, 34, 58, 60, 61, 36, 37, 62, 38, 39, 66, 61, 67, 40, 68, 41, 50, 53, 68, 55, 56, 59, 63, 64, 65, 69, 3]
def f (i : L) := ftab[i.val]!
private def finv : Array (List L) := #[[2], [0], [8], [69], [10], [11], [14], [1], [3], [4], [18], [5], [19], [20], [6], [23], [7], [25], [26], [9], [12, 29], [13, 42], [30], [32], [36], [15], [16], [38], [17], [], [39], [], [41], [43], [44], [21], [48], [49], [51], [52], [56], [58], [], [22], [24], [27], [28], [33], [34], [31, 35], [59], [37], [40], [60], [], [62], [63], [], [45], [64], [46], [47, 54], [50], [65], [66], [67], [53], [55], [57, 61], [68]]
def fpre (i : L) := finv[i.val]!
private theorem f_pre : ∀ a i, a ∈ fpre i ↔ f a = i := by decide +kernel
private def gtab : Array L := #[7, 27, 1, 31, 9, 0, 14, 45, 47, 39, 16, 50, 4, 42, 38, 18, 24, 29, 25, 14, 26, 8, 28, 17, 5, 68, 2, 11, 41, 35, 59, 44, 36, 43, 33, 46, 57, 21, 30, 12, 13, 51, 3, 48, 56, 53, 23, 62, 61, 66, 67, 22, 32, 60, 34, 49, 54, 15, 19, 55, 52, 63, 20, 64, 69, 40, 37, 58, 10, 65]
def g (i : L) := gtab[i.val]!
private def ginv : Array (List L) := #[[5], [2], [26], [42], [12], [24], [], [0], [21], [4], [68], [27], [39], [40], [6, 19], [57], [10], [23], [15], [58], [62], [37], [51], [46], [16], [18], [20], [1], [22], [17], [38], [3], [52], [34], [54], [29], [32], [66], [14], [9], [65], [28], [13], [33], [31], [7], [35], [8], [43], [55], [11], [41], [60], [45], [56], [59], [44], [36], [67], [30], [53], [48], [47], [61], [63], [69], [49], [50], [25], [64]]
def gpre (i : L) := ginv[i.val]!
private theorem g_pre : ∀ a i, a ∈ gpre i ↔ g a = i := by decide +kernel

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
