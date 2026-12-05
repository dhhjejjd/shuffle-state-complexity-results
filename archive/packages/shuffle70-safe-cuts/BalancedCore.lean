import FamilyCells
namespace BalancedCuts
open SafeCuts FamilyCuts Finset

def visible (r : Rec) (source : Bool) : Finset L :=
  univ.filter (fun j => r.pairs.any (fun p => bit r.axis (if source then p.1 else p.2) j))

theorem mem_visible (r : Rec) (s : Bool) (j : L) :
    j ∈ visible r s ↔ ∃ p ∈ r.pairs, j ∈ K r.axis (if s then p.1 else p.2) := by
  simp [visible,K,List.any_eq_true]

-- Saturation for a missing row. No hypothesis on the column function.
theorem transport_any {R C : Type*} [DecidableEq C] (f : R → R) (g : C → C)
    (P K : R → Finset C) (eq : ∀ i j, j ∈ K i ↔ Step f g P i j)
    (i : R) (miss : ∀ a, f a ≠ i) (deg : (K i).card = (K (f i)).card) :
    (K (f i)).image g = K i := by
  have sub : P i ⊆ K (f i) := fun j h => (eq _ _).2 (Or.inl ⟨i,h,rfl⟩)
  have img : (P i).image g = K i := by
    ext j
    constructor
    · intro hj
      obtain ⟨b,h,e⟩ := mem_image.mp hj
      exact (eq _ _).2 (Or.inr ⟨b,h,e⟩)
    · intro hj
      rcases (eq _ _).1 hj with ⟨a,_,e⟩|⟨b,h,e⟩
      · exact False.elim (miss a e)
      · exact mem_image.mpr ⟨b,h,e⟩
  have bound : (K (f i)).card ≤ (P i).card := by
    rw [← deg,← img]
    exact card_image_le
  exact eq_of_subset_of_card_le sub bound ▸ img

theorem visible_link (r : Rec) (g : L → L)
    (transport : ∀ p ∈ r.pairs, (K r.axis p.1).image g = K r.axis p.2)
    (size_eq : (visible r true).card = (visible r false).card) :
    ∀ j ∈ visible r true, link r j (g j) = true := by
  have total : (visible r true).image g = visible r false := by
    ext j
    constructor
    · intro h
      obtain ⟨b,hb,e⟩ := mem_image.mp h
      obtain ⟨p,hp,v⟩ := (mem_visible r true b).1 hb
      exact (mem_visible r false _).2 ⟨p,hp,(transport p hp) ▸ mem_image.mpr ⟨b,v,e⟩⟩
    · intro h
      obtain ⟨p,hp,v⟩ := (mem_visible r false _).1 h
      change j ∈ K r.axis p.2 at v
      rw [← transport p hp] at v
      obtain ⟨b,hb,e⟩ := mem_image.mp v
      exact mem_image.mpr ⟨b,(mem_visible r true b).2 ⟨p,hp,hb⟩,e⟩
  have inj : Set.InjOn g (visible r true : Set L) :=
    card_image_iff.mp (by rw [total,size_eq])
  intro j hj
  apply List.all_eq_true.mpr
  intro p hp
  have rel : j ∈ K r.axis p.1 ↔ g j ∈ K r.axis p.2 := by
    rw [← transport p hp]
    constructor
    · intro v; exact mem_image.mpr ⟨j,v,rfl⟩
    · intro v
      obtain ⟨b,hb,e⟩ := mem_image.mp v
      exact inj ((mem_visible r true b).2 ⟨p,hp,hb⟩) hj e ▸ hb
  simpa using (Bool.eq_iff_iff.mpr (by simpa [K] using rel) :
    bit r.axis p.1 j = bit r.axis p.2 (g j))

structure Trap where
  r : Rec
  cells : List L
def Valid (z : Trap) : Prop :=
  (visible z.r true).card = (visible z.r false).card ∧
  ((K z.r.axis z.r.d) \ visible z.r true).card < z.cells.toFinset.card ∧
  ∀ j ∈ z.cells, j ∈ K z.r.axis z.r.i ∧ j ∈ visible z.r true ∧
   (∀ k : L, link z.r j k = true → k ∉ K z.r.axis z.r.a) ∧
   (∀ b : L, b ∈ visible z.r true → link z.r b j = true → b ∉ K z.r.axis z.r.d)
instance (z : Trap) : Decidable (Valid z) := by unfold Valid; infer_instance

-- Point checks use bits directly to avoid rebuilding an entire Finset at each label.
def Fast (z : Trap) : Prop :=
  (visible z.r true).card = (visible z.r false).card ∧
  ((K z.r.axis z.r.d) \ visible z.r true).card < z.cells.toFinset.card ∧
  ∀ j ∈ z.cells, bit z.r.axis z.r.i j = true ∧
   z.r.pairs.any (fun p => bit z.r.axis p.1 j) = true ∧
   (∀ k : L, link z.r j k = true → ¬ bit z.r.axis z.r.a k = true) ∧
   (∀ b : L, z.r.pairs.any (fun p => bit z.r.axis p.1 b) = true →
      link z.r b j = true → ¬ bit z.r.axis z.r.d b = true)
instance (z : Trap) : Decidable (Fast z) := by unfold Fast; infer_instance
theorem valid_of_fast (z : Trap) (h : Fast z) : Valid z := by
  simpa only [Fast,Valid,K,visible,mem_filter,mem_univ,true_and,ite_true] using h

theorem excludes (z : Trap) (pass : Valid z) (f g : L → L)
    (par : ∀ p ∈ z.r.pairs, f p.2 = p.1) (miss : ∀ p ∈ z.r.pairs, ∀ x, f x ≠ p.2)
    (single : ∀ a, f a = z.r.i → a = z.r.a) (next : f z.r.i = z.r.d) :
    ¬ ∃ P, ∀ i j, j ∈ K z.r.axis i ↔ Step f g P i j := by
  rintro ⟨P,h⟩
  obtain ⟨balance,short,windows⟩ := pass
  have full (p) (hp : p ∈ z.r.pairs) : (K z.r.axis p.1).image g = K z.r.axis p.2 := by
    rw [← par p hp]
    exact transport_any f g P _ h _ (miss p hp) (by rw [degree,degree])
  have compat := visible_link z.r g full balance
  have sub : z.cells.toFinset ⊆ ((K z.r.axis z.r.d) \ visible z.r true).image g := by
    intro j hj
    obtain ⟨occ,vis,out,inc⟩ := windows j (List.mem_toFinset.mp hj)
    rcases (column_star f g _).1 ⟨P,h⟩ _ _ occ with ⟨a,e,v⟩|⟨b,e,v⟩
    · exact False.elim (out _ (compat j vis) (single a e ▸ v))
    · have w := next ▸ v
      refine mem_image.mpr ⟨b,mem_sdiff.mpr ⟨w,?_⟩,e⟩
      intro hb
      exact inc b hb (e ▸ compat b hb) w
  exact (Nat.not_le_of_gt short) ((card_le_card sub).trans card_image_le)
