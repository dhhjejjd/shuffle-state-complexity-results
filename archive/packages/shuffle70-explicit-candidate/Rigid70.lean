import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace ExplicitRigid70
open BigOperators
abbrev L := Fin 70
def gram (B : L → L → Bool) (j k : L) : Nat :=
  ∑ i : L, if B i j && B i k then 1 else 0
def score (B : L → L → Bool) (j : L) : Nat :=
  ∑ k : L, 71 ^ gram B j k

theorem rigid_of_score (B : L → L → Bool)
    (sc : ∀ j k, score B j = score B k → j = k)
    (rows : ∀ i k, (∀ j, B i j = B k j) → i = k)
    (u v : L ≃ L) (pres : ∀ i j, B (u i) (v j) = B i j) :
    (∀ i, u i = i) ∧ (∀ j, v j = j) := by
  have gw (j k : L) : gram B (v j) (v k) = gram B j k := by
    unfold gram
    rw [← u.sum_comp (fun i => if B i (v j) && B i (v k) then (1 : Nat) else 0)]
    simp only [pres]
  have cv (j : L) : v j = j := by
    apply sc
    unfold score
    rw [← v.sum_comp (fun k => (71 : Nat) ^ gram B (v j) k)]
    simp only [gw]
  exact ⟨fun i => rows _ _ (fun j => by simpa only [cv j] using pres i j),cv⟩
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def rowBits : Array Nat := #[11358614380157112893,
483123586717568010646,
493308741591869239628,
402816212189140550075,
24680180719713134166,
181168574349263514724,
483341828490091246412,
858692342727945129623,
35278404014294886703,
538148428335658579482,
258451007310988076154,
1003400062466830461872,
304939206187053125867,
994575315086334501082,
644604186464544016153,
318635419567255686480,
323618198087369562779,
1028916637309756117597,
488704876760933455610,
376094428891408123170,
350087651097704810499,
62198653442362519989,
864702309987008417602,
657209284812768858342,
286313378524473034470,
185347151844571311755,
618934927434443085074,
83658455706983017317,
1064228998590030822432,
31902658940686744744,
91702120690615670385,
673330828868914537870,
149977918813871949309,
797646596357302521201,
1040303102291713233601,
981931192317909084938,
8791777396371160052,
284295177212383474881,
387706612356942350437,
785124206065975776075,
39005583097379862648,
610772378791855414735,
1108592763794360021939,
434231263454095950244,
1094117850380774949420,
210066224433371393975,
752935950152648432552,
1014628800851876429105,
131293803943150614273,
432767298542583998927,
166222302400605657938,
100334192780852287119,
1165112945829134516893,
748708330675374172889,
494696869346476068887,
1118877780303618976865,
890856115782581611719,
263053833240564438156,
236184797570642637200,
709643239004211071200,
953880855679967296664,
703819403841609546278,
1113542318062332599598,
1117461085364920109142,
246897557146343102537,
1009986276441457420156,
843820757977228100116,
1065355451093186242050,
924559385652532119425,
598848813637631058220]
def table (i j : L) : Bool := (rowBits[i.val]!).testBit j.val
def scores : Array Nat := #[12345978255613854726489315733801637626049673221105074361459600,
12345978255613854726489315725424995241450051266030506214097300,
12345978255613854726489315725571737543971604084755201101930800,
12345978255613854726489315723526416730570779344411522105600700,
12345978255613854726489315727641755019526318130651779815354700,
12345978255613854726489315725598072750180947636105976948032700,
12345978255613854726489315729684238333452894719036951611676800,
12345978255613854726489315725540526830043666168254438871301600,
12345978255613854726489315729714238753379733989244332454371300,
12345978255613854726489315731873875232851894945720343675308000,
12345978255613854726489315727699323936192992332536041417423200,
12345978255613854726489315723439252727909674166931625434354600,
12345978255613854726489315733889184046521239388303967838666100,
12345978255613854726489315725568060831989411998882234342669500,
12345978255613854726489315729889365847894619137271281023447700,
12345978255613854726489315727788508900720012745532811023637800,
12345978255613854726489315727525858221448063306059743387130500,
12345978255613854726489315727583797895713112040970353247101000,
12345978255613854726489315729684637958456677544710503782749800,
12345978255613854726489315725511319790380876222176019652747400,
12345978255613854726489315725569299831448528848146532858385500,
12345978255613854726489315729655870667112939565152941067937700,
12345978255613854726489315733949619007305289086837704652962100,
12345978255613854726489315725424978034256729430075950848984700,
12345978255613854726489315727670956189445591749512056315903200,
12345978255613854726489315729829770502788239749748214227137400,
12345978255613854726489315727610943851327216842080932867845500,
12345978255613854726489315725511736622577980883804127188933000,
12345978255613854726489315729803029881106543243249380379909800,
12345978255613854726489315727670128394794898753473983961537700,
12345978255613854726489315725629717503499312050189402079960100,
12345978255613854726489315723322910471451242675484201230116500,
12345978255613854726489315725598883337638318796189493937285600,
12345978255613854726489315727582165222533673353786957505926500,
12345978255613854726489315731817950731116690548248438590081200,
12345978255613854726489315729659142205977614214694111169243900,
12345978255613854726489315725511325499309501691114213255191300,
12345978255613854726489315729655471202924047597759338012426500,
12345978255613854726489315727645020607107531792438494971046400,
12345978255613854726489315725569687957055116075407385596961900,
12345978255613854726489315727641772146312194537466360622686400,
12345978255613854726489315723555606643447692883675360516823200,
12345978255613854726489315727670533648319861618945755177273700,
12345978255613854726489315725570127624966722612788267542923100,
12345978255613854726489315729745483962101761006794179973006600,
12345978255613854726489315723322505137518834380872455456599600,
12345978255613854726489315723469681478298314465783475575903400,
12345978255613854726489315727672594732368546763913594775083400,
12345978255613854726489315727525024555921354751407190644931400,
12345978255613854726489315729772624208787240338966565991307200,
12345978255613854726489315721339628666963333547026712219256500,
12345978255613854726489315723352517136117815447236172619743700,
12345978255613854726489315723409663350843868660274183967620900,
12345978255613854726489315725423350909191025353550799594692300,
12345978255613854726489315731903881361707359684865918120446400,
12345978255613854726489315725568460456993194824555786513742500,
12345978255613854726489315733890828378780265300783674458071100,
12345978255613854726489315727643804605310306908603257650495700,
12345978255613854726489315729890582010506734879386467459560200,
12345978255613854726489315735872477188458954025497869496633000,
12345978255613854726489315729890188337918912272863707903929600,
12345978255613854726489315725541737042504820154011508031627500,
12345978255613854726489315731612817264259005910863316562867900,
12345978255613854726489315725365393865785264693009347584219500,
12345978255613854726489315725453756663050272918369926210903700,
12345978255613854726489315725629289091497566361008620553497000,
12345978255613854726489315727583809555925198497663001795159400,
12345978255613854726489315729714250251644430356260694217040000,
12345978255613854726489315725540515331778969801238077108632900,
12345978255613854726489315731757926731653729952728328924137200]

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN f n + f n

theorem sumN_eq (f : Nat → Nat) (n : Nat) : sumN f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN,Finset.sum_range_succ,ih]

def cell (i j : Nat) := (rowBits[i]!).testBit j
def fastGram (j k : Nat) := sumN (fun i => if cell i j && cell i k then 1 else 0) 70
def fastScore (j : Nat) := sumN (fun k => (71:Nat)^fastGram j k) 70

theorem fastGram_eq (j k : L) : gram table j k = fastGram j.val k.val := by
  unfold gram fastGram
  rw [sumN_eq]
  exact Fin.sum_univ_eq_sum_range (fun i => if cell i j.val && cell i k.val then (1:Nat) else 0) 70

theorem fastScore_eq (j : L) : score table j = fastScore j.val := by
  unfold score fastScore
  simp_rw [fastGram_eq]
  rw [sumN_eq]
  exact Fin.sum_univ_eq_sum_range (fun k => (71:Nat)^fastGram j.val k) 70

def verified : Nat → Prop
  | 0 => True
  | n+1 => verified n ∧ fastScore n = scores[n]!

theorem verified_get {n j : Nat} (v : verified n) (h : j<n) :
    fastScore j = scores[j]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : j=n
    · exact e.symm ▸ v.2
    · exact ih v.1 (by omega)
theorem ok0 : verified 0 := True.intro
theorem ok1 : verified 1 := ⟨ok0, by decide +kernel⟩
theorem ok2 : verified 2 := ⟨ok1, by decide +kernel⟩
theorem ok3 : verified 3 := ⟨ok2, by decide +kernel⟩
theorem ok4 : verified 4 := ⟨ok3, by decide +kernel⟩
theorem ok5 : verified 5 := ⟨ok4, by decide +kernel⟩
theorem ok6 : verified 6 := ⟨ok5, by decide +kernel⟩
theorem ok7 : verified 7 := ⟨ok6, by decide +kernel⟩
theorem ok8 : verified 8 := ⟨ok7, by decide +kernel⟩
theorem ok9 : verified 9 := ⟨ok8, by decide +kernel⟩
theorem ok10 : verified 10 := ⟨ok9, by decide +kernel⟩
theorem ok11 : verified 11 := ⟨ok10, by decide +kernel⟩
theorem ok12 : verified 12 := ⟨ok11, by decide +kernel⟩
theorem ok13 : verified 13 := ⟨ok12, by decide +kernel⟩
theorem ok14 : verified 14 := ⟨ok13, by decide +kernel⟩
theorem ok15 : verified 15 := ⟨ok14, by decide +kernel⟩
theorem ok16 : verified 16 := ⟨ok15, by decide +kernel⟩
theorem ok17 : verified 17 := ⟨ok16, by decide +kernel⟩
theorem ok18 : verified 18 := ⟨ok17, by decide +kernel⟩
theorem ok19 : verified 19 := ⟨ok18, by decide +kernel⟩
theorem ok20 : verified 20 := ⟨ok19, by decide +kernel⟩
theorem ok21 : verified 21 := ⟨ok20, by decide +kernel⟩
theorem ok22 : verified 22 := ⟨ok21, by decide +kernel⟩
theorem ok23 : verified 23 := ⟨ok22, by decide +kernel⟩
theorem ok24 : verified 24 := ⟨ok23, by decide +kernel⟩
theorem ok25 : verified 25 := ⟨ok24, by decide +kernel⟩
theorem ok26 : verified 26 := ⟨ok25, by decide +kernel⟩
theorem ok27 : verified 27 := ⟨ok26, by decide +kernel⟩
theorem ok28 : verified 28 := ⟨ok27, by decide +kernel⟩
theorem ok29 : verified 29 := ⟨ok28, by decide +kernel⟩
theorem ok30 : verified 30 := ⟨ok29, by decide +kernel⟩
theorem ok31 : verified 31 := ⟨ok30, by decide +kernel⟩
theorem ok32 : verified 32 := ⟨ok31, by decide +kernel⟩
theorem ok33 : verified 33 := ⟨ok32, by decide +kernel⟩
theorem ok34 : verified 34 := ⟨ok33, by decide +kernel⟩
theorem ok35 : verified 35 := ⟨ok34, by decide +kernel⟩
theorem ok36 : verified 36 := ⟨ok35, by decide +kernel⟩
theorem ok37 : verified 37 := ⟨ok36, by decide +kernel⟩
theorem ok38 : verified 38 := ⟨ok37, by decide +kernel⟩
theorem ok39 : verified 39 := ⟨ok38, by decide +kernel⟩
theorem ok40 : verified 40 := ⟨ok39, by decide +kernel⟩
theorem ok41 : verified 41 := ⟨ok40, by decide +kernel⟩
theorem ok42 : verified 42 := ⟨ok41, by decide +kernel⟩
theorem ok43 : verified 43 := ⟨ok42, by decide +kernel⟩
theorem ok44 : verified 44 := ⟨ok43, by decide +kernel⟩
theorem ok45 : verified 45 := ⟨ok44, by decide +kernel⟩
theorem ok46 : verified 46 := ⟨ok45, by decide +kernel⟩
theorem ok47 : verified 47 := ⟨ok46, by decide +kernel⟩
theorem ok48 : verified 48 := ⟨ok47, by decide +kernel⟩
theorem ok49 : verified 49 := ⟨ok48, by decide +kernel⟩
theorem ok50 : verified 50 := ⟨ok49, by decide +kernel⟩
theorem ok51 : verified 51 := ⟨ok50, by decide +kernel⟩
theorem ok52 : verified 52 := ⟨ok51, by decide +kernel⟩
theorem ok53 : verified 53 := ⟨ok52, by decide +kernel⟩
theorem ok54 : verified 54 := ⟨ok53, by decide +kernel⟩
theorem ok55 : verified 55 := ⟨ok54, by decide +kernel⟩
theorem ok56 : verified 56 := ⟨ok55, by decide +kernel⟩
theorem ok57 : verified 57 := ⟨ok56, by decide +kernel⟩
theorem ok58 : verified 58 := ⟨ok57, by decide +kernel⟩
theorem ok59 : verified 59 := ⟨ok58, by decide +kernel⟩
theorem ok60 : verified 60 := ⟨ok59, by decide +kernel⟩
theorem ok61 : verified 61 := ⟨ok60, by decide +kernel⟩
theorem ok62 : verified 62 := ⟨ok61, by decide +kernel⟩
theorem ok63 : verified 63 := ⟨ok62, by decide +kernel⟩
theorem ok64 : verified 64 := ⟨ok63, by decide +kernel⟩
theorem ok65 : verified 65 := ⟨ok64, by decide +kernel⟩
theorem ok66 : verified 66 := ⟨ok65, by decide +kernel⟩
theorem ok67 : verified 67 := ⟨ok66, by decide +kernel⟩
theorem ok68 : verified 68 := ⟨ok67, by decide +kernel⟩
theorem ok69 : verified 69 := ⟨ok68, by decide +kernel⟩
theorem ok70 : verified 70 := ⟨ok69, by decide +kernel⟩
theorem recorded_scores (j : L) : score table j = scores[j.val]! :=
  (fastScore_eq j).trans (verified_get ok70 j.isLt)

def uniqueOK := (List.range 70).all (fun j => (List.range 70).all (fun k =>
  (scores[j]! != scores[k]!) || (j == k)))
theorem uniqueOK_true : uniqueOK = true := by decide +kernel

theorem scores_distinct (j k : L) (e : scores[j.val]! = scores[k.val]!) : j=k := by
  have t := (List.all_eq_true.mp ((List.all_eq_true.mp uniqueOK_true) j.val (List.mem_range.mpr j.isLt))) k.val (List.mem_range.mpr k.isLt)
  apply Fin.ext
  simpa [e] using t

def rowsOK := (List.range 70).all (fun i => (List.range 70).all (fun k =>
  (i == k) || (List.range 70).any (fun j => cell i j != cell k j)))
theorem rowsOK_true : rowsOK = true := by decide +kernel

theorem rows_distinct (i k : L) (h : ∀ j, table i j = table k j) : i=k := by
  have t := (List.all_eq_true.mp ((List.all_eq_true.mp rowsOK_true) i.val (List.mem_range.mpr i.isLt))) k.val (List.mem_range.mpr k.isLt)
  by_contra ne
  have hv : i.val ≠ k.val := fun eq => ne (Fin.ext eq)
  have existsBit : (List.range 70).any (fun j => cell i.val j != cell k.val j) = true := by simpa [hv] using t
  obtain ⟨j,hj,hd⟩ := List.any_eq_true.mp existsBit
  have same : cell i.val j = cell k.val j := h ⟨j,List.mem_range.mp hj⟩
  simp [same] at hd

theorem candidate_rigid (u v : L ≃ L)
    (p : ∀ i j, table (u i) (v j) = table i j) :
    (∀ i, u i = i) ∧ (∀ j, v j = j) := by
  apply rigid_of_score table _ rows_distinct u v p
  intro j k eq
  exact scores_distinct j k (by simpa only [recorded_scores] using eq)
-- For involutions, applying (u,v) interchanges the two images of the same source.
theorem only_identity_double_involution (u v : L ≃ L)
    (hu : ∀ i, u (u i)=i) (hv : ∀ j, v (v j)=j)
    (P : L → L → Prop)
    (eq : ∀ i j, table i j = true ↔
      (∃ a, P a j ∧ u a=i) ∨ (∃ b, P i b ∧ v b=j)) :
    (∀ i, u i=i) ∧ (∀ j, v j=j) := by
  have forward (i j : L) (h : table i j = true) : table (u i) (v j) = true := by
    apply (eq _ _).2
    rcases (eq i j).1 h with ⟨a,ha,ea⟩ | ⟨b,hb,eb⟩
    · have back : u i = a := ea ▸ hu a
      exact Or.inr ⟨j,back.symm ▸ ha,rfl⟩
    · have back : v j = b := eb ▸ hv b
      exact Or.inl ⟨i,back.symm ▸ hb,rfl⟩
  apply candidate_rigid u v
  intro i j
  have rev : table (u i) (v j) = true → table i j = true := by
    intro h
    simpa only [hu,hv] using forward (u i) (v j) h
  have dir := forward i j
  cases h : table i j <;> cases h' : table (u i) (v j) <;> simp_all

#print axioms only_identity_double_involution
#print axioms candidate_rigid
end ExplicitRigid70
