import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

namespace ShuffleTrace
variable {R C : Type*} [DecidableEq C]

def Step (u : R → R) (v : C → C) (P : R → Finset C) (i : R) (j : C) : Prop :=
  (∃ a, j ∈ P a ∧ u a = i) ∨ (∃ b, b ∈ P i ∧ v b = j)

theorem transport (u : R → R) (v : C → C) (P K : R → Finset C) (i : R)
    (step : ∀ r c, c ∈ K r ↔ Step u v P r c) (miss : ∀ a, u a ≠ i)
    (degree : (K i).card = (K (u i)).card) :
    P i = K (u i) ∧ (K (u i)).image v = K i ∧ Set.InjOn v (K (u i) : Set C) := by
  have sub : P i ⊆ K (u i) := fun j hj => (step _ _).2 (Or.inl ⟨i,hj,rfl⟩)
  have img : (P i).image v = K i := by
    ext j
    constructor
    · intro h
      obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp h
      exact (step _ _).2 (Or.inr ⟨b,hb,eq⟩)
    · intro h
      rcases (step _ _).1 h with ⟨a,_,eq⟩ | ⟨b,hb,eq⟩
      · exact False.elim (miss a eq)
      · exact Finset.mem_image.mpr ⟨b,hb,eq⟩
  have bound : (K (u i)).card ≤ (P i).card := by
    rw [← degree, ← img]
    exact Finset.card_image_le
  have eq := Finset.eq_of_subset_of_card_le sub bound
  have full : (K (u i)).image v = K i := eq ▸ img
  refine ⟨eq,full,Finset.card_image_iff.mp ?_⟩
  rw [full,degree]

-- Every discarded difference-label is charged to a distinct moved image label.
theorem loss_bound (S T J : Finset C) (v : C → C) (inject : Set.InjOn v (S : Set C))
    (image : S.image v = T) (inside : T ⊆ J) :
    ((S \ T).filter (fun y => y ∈ J ∨ v y ∈ S)).card ≤
    (J.filter (fun c => v c ≠ c)).card := by
  classical
  let charge := fun y : C => if y ∈ J then y else v y
  let L := (S \ T).filter (fun y => y ∈ J ∨ v y ∈ S)
  have data : ∀ y ∈ L, y ∈ S ∧ y ∉ T ∧ v y ∈ T ∧ (y ∈ J ∨ v y ∈ S) := by
    intro y hy
    obtain ⟨hst,alt⟩ := Finset.mem_filter.mp hy
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hst
    exact ⟨hs,ht,image ▸ Finset.mem_image_of_mem v hs,alt⟩
  apply Finset.card_le_card_of_injOn charge
  · intro y hy
    obtain ⟨hs,ht,hv,alt⟩ := data y hy
    change charge y ∈ J.filter (fun c => v c ≠ c)
    by_cases h : y ∈ J
    · simp only [charge,ite_eq_left h,Finset.mem_filter]
      exact ⟨h,fun e => ht (e ▸ hv)⟩
    · have hvS := alt.resolve_left h
      simp only [charge,ite_eq_right h,Finset.mem_filter]
      exact ⟨inside hv,fun e => ht ((inject hvS hs e) ▸ hv)⟩
  · intro y hy z hz equ
    obtain ⟨ys,yt,yv,_⟩ := data y hy
    obtain ⟨zs,zt,zv,_⟩ := data z hz
    by_cases a : y ∈ J <;> by_cases b : z ∈ J <;> simp [charge,a,b] at equ
    · exact equ
    · exact False.elim (yt (equ.symm ▸ zv))
    · exact False.elim (zt (equ ▸ yv))
    · exact inject ys zs equ

theorem missing_parents_injective (u : R → R) (v : C → C) (P K : R → Finset C)
    (step : ∀ r c, c ∈ K r ↔ Step u v P r c)
    (degrees : ∀ i, (K i).card = (K (u i)).card) (distinctRows : Function.Injective K)
    (a b : R) (ma : ∀ r, u r ≠ a) (mb : ∀ r, u r ≠ b) (e : u a = u b) : a = b := by
  apply distinctRows
  calc K a = (K (u a)).image v := (transport u v P K a step ma (degrees a)).2.1.symm
       _ = (K (u b)).image v := by rw [e]
       _ = K b := (transport u v P K b step mb (degrees b)).2.1

theorem unique_second_fiber {X : Type*} (f : X → X) (x a : X) (ea : f a = x)
    (notSecond : ∀ i, f (f i) ≠ x)
    (inj : ∀ s t, (∀ j, f j ≠ s) → (∀ j, f j ≠ t) → f s = f t → s = t)
    (b : X) (eb : f b = x) : b = a := by
  exact inj b a (fun j eq => notSecond j ((congrArg f eq).trans eb))
    (fun j eq => notSecond j ((congrArg f eq).trans ea)) (eb.trans ea.symm)

omit [DecidableEq C] in
theorem exclusive_cell (u : R → R) (v : C → C) (P : R → Finset C)
    (a : R) (b : C) (ma : ∀ r, u r ≠ a) (mb : ∀ c, v c ≠ b)
    (ua : ∀ r, u r = u a → r = a) (vb : ∀ c, v c = v b → c = b) :
    Step u v P (u a) b ↔ Step u v P a (v b) := by
  constructor
  · rintro (⟨r,hr,er⟩ | ⟨c,_,ec⟩)
    · exact Or.inr ⟨b,ua r er ▸ hr,rfl⟩
    · exact False.elim (mb c ec)
  · rintro (⟨r,_,er⟩ | ⟨c,hc,ec⟩)
    · exact False.elim (ma r er)
    · exact Or.inl ⟨a,vb c ec ▸ hc,rfl⟩

def columns [Fintype R] (T : R → Finset C) (j : C) : Finset R :=
  Finset.univ.filter (fun i => j ∈ T i)

theorem full_cross [Fintype R] [DecidableEq R] (u : R → R) (v : C → C)
    (P K : R → Finset C) (a : R) (b : C)
    (eq : ∀ r c, c ∈ K r ↔ Step u v P r c)
    (ma : ∀ r, u r ≠ a) (mb : ∀ c, v c ≠ b)
    (dr : (K a).card = (K (u a)).card)
    (dc : (columns K b).card = (columns K (v b)).card) :
    b ∈ K (u a) ↔ v b ∈ K a := by
  have turned : ∀ j i, i ∈ columns K j ↔ Step v u (columns P) j i := by
    intro j i
    simpa only [columns, Finset.mem_filter, Finset.mem_univ, true_and, Step, or_comm]
      using (eq i j)
  have row := (transport u v P K a eq ma dr).1
  have col := (transport v u (columns P) (columns K) b turned mb dc).1
  have key : a ∈ columns P b ↔ a ∈ columns K (v b) := by rw [col]
  simpa only [columns,Finset.mem_filter,Finset.mem_univ,true_and,row] using key

#print axioms full_cross
#print axioms missing_parents_injective
#print axioms unique_second_fiber
#print axioms exclusive_cell
#print axioms transport
#print axioms loss_bound
end ShuffleTrace
