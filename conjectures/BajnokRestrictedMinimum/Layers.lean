module

public import conjectures.BajnokRestrictedMinimum.Statement
import Mathlib.Tactic.Ring

@[expose] public section
namespace BajnokRestrictedMinimum
open Finset BajnokRestrictedInverse
open scoped Pointwise

theorem mem_restricted_two {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {z : G} :
    z ∈ restricted 2 A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x+y=z := by
  constructor
  · rintro hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hcard
    exact ⟨x,hsub (by simp),y,hsub (by simp),hxy,by simp [hxy]⟩
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    exact mem_image.mpr ⟨{x,y}, mem_powersetCard.mpr
      ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), by simp [hxy]⟩, by simp [hxy]⟩

/-- Coordinate x in coset i of the subgroup of order h. -/
def entry {h : ℕ} (q i : ℕ) (x : ZMod h) : ZMod (h*q) := (i+q*x.val : ℕ)

theorem entry_add {h : ℕ} [NeZero h] (q i j : ℕ) (x y : ZMod h) :
    entry q i x + entry q j y = entry q (i+j) (x+y) := by
  unfold entry
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, ZMod.val_add]
  have hc := ((Nat.mod_modEq (x.val+y.val) h).symm.mul_left' q).add_left (i+j)
  simpa only [Nat.mul_comm h q, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm] using hc

theorem entry_inj {h q i j : ℕ} [NeZero h] {x y : ZMod h} (hi : i<q) (hj : j<q) :
    entry q i x = entry q j y ↔ i=j ∧ x=y := by
  have bound {a : ℕ} (ha : a<q) (z : ZMod h) : a+q*z.val<h*q := calc
    a+q*z.val < q*(z.val+1) := by rw [Nat.mul_succ]; omega
    _ ≤ h*q := by rw [Nat.mul_comm h]; exact Nat.mul_le_mul_left _ z.val_lt
  constructor
  · intro he
    have e := congrArg ZMod.val he
    simp only [entry,ZMod.val_natCast_of_lt (bound hi x),ZMod.val_natCast_of_lt (bound hj y)] at e
    have ije := congrArg (·%q) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at ije
    subst j
    exact ⟨rfl,ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e))⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def layer {h : ℕ} (q i : ℕ) (C : Finset (ZMod h)) := C.image (entry q i)

def full (h q r : ℕ) [NeZero h] : Finset (ZMod (h*q)) :=
  ((range r) ×ˢ (univ : Finset (ZMod h))).image fun z ↦ entry q z.1 z.2

/-- The first r full cosets, followed by C in coset r. -/
def stack {h : ℕ} [NeZero h] (q r : ℕ) (C : Finset (ZMod h)) :=
  full h q r ∪ layer q r C

theorem mem_full {h q r : ℕ} [NeZero h] {z : ZMod (h*q)} :
    z ∈ full h q r ↔ ∃ i<r, ∃ x : ZMod h, entry q i x=z := by
  simp [full,Prod.exists]

theorem mem_stack {h q r : ℕ} [NeZero h] {C : Finset (ZMod h)} {z : ZMod (h*q)} :
    z ∈ stack q r C ↔ ∃ i≤r, ∃ x : ZMod h, (i=r → x∈C) ∧ entry q i x=z := by
  rw [stack,mem_union,mem_full]
  constructor
  · rintro (⟨i,hi,x,rfl⟩ | ht)
    · exact ⟨i,hi.le,x,by omega,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact ⟨r,le_rfl,x,fun _ ↦ hx,rfl⟩
  · rintro ⟨i,hi,x,hx,rfl⟩
    rcases hi.lt_or_eq with h|rfl
    · exact Or.inl ⟨i,h,x,rfl⟩
    · exact Or.inr (mem_image_of_mem _ (hx rfl))

theorem card_full {h q r : ℕ} [NeZero h] (hr : r≤q) :
    (full h q r).card = r*h := by
  unfold full
  rw [card_image_of_injOn,card_product,card_range,card_univ,ZMod.card]
  rintro ⟨i,x⟩ ha ⟨j,y⟩ hb he
  obtain ⟨hi,hx⟩ := (entry_inj ((mem_range.mp (mem_product.mp ha).1).trans_le hr)
    ((mem_range.mp (mem_product.mp hb).1).trans_le hr)).mp he
  exact Prod.ext hi hx

theorem card_full_le {h : ℕ} [NeZero h] (q r : ℕ) : (full h q r).card ≤ r*h := by
  exact card_image_le.trans (by simp)

theorem card_layer {h q i : ℕ} [NeZero h] (hi : i<q) (C : Finset (ZMod h)) :
    (layer q i C).card = C.card :=
  card_image_of_injective _ (fun _ _ he ↦ ((entry_inj hi hi).mp he).2)

theorem restricted_layer_zero {h q : ℕ} [NeZero h] (hq : 0<q) (C : Finset (ZMod h)) :
    restricted 2 (layer q 0 C) = layer q 0 (restricted 2 C) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_two.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨x+y,mem_restricted_two.mpr ⟨x,hx,y,hy,fun e ↦ hab (e ▸ rfl),rfl⟩,
      (entry_add q 0 0 x y).symm⟩
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_restricted_two.mp hw
    exact mem_restricted_two.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,
      fun e ↦ hxy ((entry_inj hq hq).mp e).2,entry_add ..⟩

theorem card_stack {h q r : ℕ} [NeZero h] (hr : r<q) (C : Finset (ZMod h)) :
    (stack q r C).card = r*h+C.card := by
  have hd : Disjoint (full h q r) (layer q r C) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hc
    obtain ⟨i,hi,x,rfl⟩ := mem_full.mp hz
    obtain ⟨y,_,he⟩ := mem_image.mp hc
    exact hi.ne (((entry_inj hr (hi.trans hr)).mp he).1.symm)
  rw [stack,card_union_of_disjoint hd,card_full hr.le,card_layer hr]

theorem full_add_subset (h q r : ℕ) [NeZero h] :
    full h q (r+1) + full h q (r+1) ⊆ full h q (2*r+1) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨i,hi,x,rfl⟩ := mem_full.mp ha
  obtain ⟨j,hj,y,rfl⟩ := mem_full.mp hb
  exact mem_full.mpr ⟨i+j,by omega,x+y,(entry_add ..).symm⟩

/-- A full cyclic group of order at least three represents every residue by distinct summands. -/
theorem full_pair {h : ℕ} [NeZero h] (hh : 3≤h) (z : ZMod h) :
    ∃ x y : ZMod h, x≠y ∧ x+y=z := by
  by_cases hz : z=0
  · subst z
    refine ⟨1,-1,?_,by simp⟩
    intro he
    have he' : ((2:ℕ) : ZMod h)=0 := by
      change (2:ZMod h)=0
      calc
        2 = (1:ZMod h)+1 := by ring
        _ = 0 := by nth_rw 1 [he]; simp
    have hd := (ZMod.natCast_eq_zero_iff 2 h).mp he'
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  · exact ⟨0,z,Ne.symm hz,zero_add _⟩

/-- Restricted doubling preserves the last coset and doubles the number of full cosets. -/
theorem restricted_stack {h q r : ℕ} [NeZero h] {C : Finset (ZMod h)}
    (hh : 3≤h) (hr : 0<r) (hq : r<q) (hc : C.Nonempty) :
    restricted 2 (stack q r C) = stack q (2*r) (restricted 2 C) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_two.mp hz
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_stack.mp ha
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_stack.mp hb
    refine mem_stack.mpr ⟨i+j,by omega,x+y,?_,(entry_add ..).symm⟩
    intro he
    obtain rfl : i=r := by omega
    obtain rfl : j=i := by omega
    exact mem_restricted_two.mpr ⟨x,hx rfl,y,hy rfl,fun e ↦ hab (e ▸ rfl),rfl⟩
  · intro hz
    obtain ⟨i,hi,z,htop,rfl⟩ := mem_stack.mp hz
    have occupied {j : ℕ} {w : ZMod h} (hj : j≤r) (hw : j=r → w∈C) :
        entry q j w ∈ stack q r C := mem_stack.mpr ⟨j,hj,w,hw,rfl⟩
    have make {a b : ℕ} {x y : ZMod h} (ha : entry q a x ∈ stack q r C)
        (hb : entry q b y ∈ stack q r C) (hne : ¬(a=b ∧ x=y))
        (ha' : a≤r) (hb' : b≤r) (hab : a+b=i) (hxy : x+y=z) :
        entry q i z ∈ restricted 2 (stack q r C) := by
      apply mem_restricted_two.mpr
      exact ⟨_,ha,_,hb,fun e ↦ hne ((entry_inj (by omega) (by omega)).mp e),
        by rw [entry_add,hab,hxy]⟩
    by_cases he : i=2*r
    · obtain ⟨x,hx,y,hy,hxy,hs⟩ := mem_restricted_two.mp (htop he)
      exact make (occupied le_rfl fun _ ↦ hx) (occupied le_rfl fun _ ↦ hy)
        (fun e ↦ hxy e.2) le_rfl le_rfl (by omega) hs
    by_cases hzero : i=0
    · obtain ⟨x,y,hxy,hs⟩ := full_pair hh z
      exact make (a:=0) (b:=0) (x:=x) (y:=y) (occupied (by omega) (by omega))
        (occupied (by omega) (by omega)) (fun e ↦ hxy e.2) (by omega) (by omega) (by omega) hs
    by_cases hil : i<r
    · exact make (a:=0) (b:=i) (x:=0) (y:=z) (occupied (by omega) (by omega))
        (occupied hil.le (by omega)) (by omega) (by omega) hil.le (by omega) (zero_add _)
    · obtain ⟨x,hx⟩ := hc
      exact make (a:=r) (b:=i-r) (x:=x) (y:=z-x) (occupied le_rfl fun _ ↦ hx)
        (occupied (by omega) (by omega)) (by omega) le_rfl (by omega) (by omega) (by rw [add_comm,sub_add_cancel])

/-- Once the full sum cosets wrap around the quotient, they fill the ambient group. -/
theorem restricted_stack_wrap {h q r : ℕ} [NeZero h] [NeZero q] {C : Finset (ZMod h)}
    (hh : 3≤h) (hr : 0<r) (hq : r<q) (hw : q≤2*r) (hc : C.Nonempty) :
    restricted 2 (stack q r C)=univ := by
  rw [restricted_stack hh hr hq hc]
  have hu : full h q q=(univ : Finset (ZMod (h*q))) := by
    apply eq_univ_of_card
    rw [card_full le_rfl,ZMod.card,Nat.mul_comm]
  apply eq_univ_of_forall
  intro z
  obtain ⟨i,hi,x,rfl⟩ := mem_full.mp (hu ▸ mem_univ z)
  exact mem_union_left _ (mem_full.mpr ⟨i,hi.trans_le hw,x,rfl⟩)

end BajnokRestrictedMinimum
