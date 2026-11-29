module

public import conjectures.BajnokRestrictedMinimum.Layers
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

@[expose] public section
namespace BajnokRestrictedMinimum
open Finset BajnokRestrictedInverse

/-- Integers from 0 through u inside the group of order 2u+1. -/
def half (u : ℕ) : Finset (ZMod (2*u+1)) :=
  (range (u+1)).image Nat.cast

private theorem cast_inj {d a b : ℕ} (ha : a<d) (hb : b<d)
    (e : (a : ZMod d)=b) : a=b := by
  simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val e

private theorem half_card (u : ℕ) : (half u).card=u+1 := by
  unfold half
  rw [card_image_of_injOn,card_range]
  intro a ha b hb e
  have := mem_range.mp ha
  have := mem_range.mp hb
  exact cast_inj (by omega) (by omega) e

private theorem zero_half (u : ℕ) : 0∈half u :=
  mem_image.mpr ⟨0,mem_range.mpr (by omega),Nat.cast_zero⟩

private theorem half_sums {u : ℕ} (hu : 0<u) :
    (restricted 2 (half u)).card = 2*u-1 := by
  have he : restricted 2 (half u) =
      (Icc 1 (2*u-1)).image (Nat.cast : ℕ → ZMod (2*u+1)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_restricted_two.mp hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      have := mem_range.mp ha
      have := mem_range.mp hb
      have hab : a≠b := fun e ↦ hxy (e ▸ rfl)
      exact mem_image.mpr ⟨a+b,mem_Icc.mpr ⟨by omega,by omega⟩,Nat.cast_add ..⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
      have pair {a b : ℕ} (ha : a≤u) (hb : b≤u) (hab : a≠b) (hs : a+b=j) :
          (j : ZMod (2*u+1)) ∈ restricted 2 (half u) :=
        mem_restricted_two.mpr ⟨a,mem_image.mpr ⟨a,mem_range.mpr (by omega),rfl⟩,
          b,mem_image.mpr ⟨b,mem_range.mpr (by omega),rfl⟩,
          fun e ↦ hab (cast_inj (by omega) (by omega) e),by rw [←Nat.cast_add,hs]⟩
      by_cases h : j≤u
      · exact pair (a:=0) (b:=j) (by omega) h (by omega) (by omega)
      · exact pair (a:=u) (b:=j-u) le_rfl (by omega) (by omega) (by omega)
  rw [he,card_image_of_injOn,Nat.card_Icc]
  · omega
  · intro a ha b hb e
    have := (mem_Icc.mp ha).2
    have := (mem_Icc.mp hb).2
    exact cast_inj (by omega) (by omega) e

def core (d q e : ℕ) [NeZero d] : Finset (ZMod (d*q)) :=
  ((Ico 1 e) ×ˢ (univ : Finset (ZMod d))).image fun z ↦ entry q z.1 z.2

private theorem mem_core {d q e : ℕ} [NeZero d] {z : ZMod (d*q)} :
    z ∈ core d q e ↔ ∃ i, (0 < i ∧ i < e) ∧ ∃ x : ZMod d, entry q i x=z := by
  simp [core,Prod.exists, Nat.succ_le_iff]

def front {d : ℕ} [NeZero d] (q e : ℕ) (A : Finset (ZMod d)) :=
  layer q 0 A ∪ core d q e

private theorem front_card {d q e : ℕ} [NeZero d] (hq : 0<q) (he : e≤q)
    (A : Finset (ZMod d)) : (front q e A).card=A.card+(e-1)*d := by
  have sep : Disjoint (layer q 0 A) (core d q e) := by
    refine disjoint_left.mpr ?_
    intro z hz hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    obtain ⟨i,⟨hp,hil⟩,x,hx⟩ := mem_core.mp hi
    exact hp.ne' ((entry_inj (hil.trans_le he) hq).mp hx).1
  rw [front,card_union_of_disjoint sep,layer,card_image_of_injective _
    (fun _ _ h ↦ ((entry_inj hq hq).mp h).2),core,card_image_of_injOn,card_product,
    Nat.card_Ico,card_univ,ZMod.card]
  rintro ⟨i,x⟩ ha ⟨j,y⟩ hb eq
  obtain ⟨h₁,h₂⟩ := (entry_inj (((mem_Ico.mp (mem_product.mp ha).1).2).trans_le he)
    (((mem_Ico.mp (mem_product.mp hb).1).2).trans_le he)).mp eq
  exact Prod.ext h₁ h₂

def upperHalf (u : ℕ) := (half u).image (fun x ↦ x+(u : ZMod (2*u+1)))

/-- Bajnok's two partial end cosets, with all intermediate cosets full. -/
def halfSet (e u : ℕ) : Finset (ZMod ((2*u+1)*(2*e))) :=
  front (2*e) e (half u) ∪ layer (2*e) e (upperHalf u)

private theorem mem_halfSet {e u : ℕ} (he : 0<e) {z : ZMod ((2*u+1)*(2*e))} :
    z∈halfSet e u ↔ ∃ i≤e, ∃ x : ZMod (2*u+1),
      (i=0 → x∈half u) ∧ (i=e → x∈upperHalf u) ∧ entry (2*e) i x=z := by
  simp only [halfSet,front,mem_union,mem_core]
  constructor
  · rintro ((h|⟨i,⟨hp,hil⟩,x,rfl⟩)|h)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨0,by omega,x,fun _ ↦ hx,by omega,rfl⟩
    · exact ⟨i,hil.le,x,by omega,by omega,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨e,le_rfl,x,by omega,fun _ ↦ hx,rfl⟩
  · rintro ⟨i,hi,x,hx,hy,rfl⟩
    by_cases h₀ : i=0
    · subst i
      exact Or.inl (Or.inl (mem_image_of_mem _ (hx rfl)))
    by_cases h₁ : i=e
    · subst i
      exact Or.inr (mem_image_of_mem _ (hy rfl))
    exact Or.inl (Or.inr ⟨i,⟨by omega,by omega⟩,x,rfl⟩)

theorem card_halfSet {e : ℕ} (he : 0<e) (u : ℕ) :
    (halfSet e u).card=e*(2*u+1)+1 := by
  have sep : Disjoint (front (2*e) e (half u)) (layer (2*e) e (upperHalf u)) := by
    refine disjoint_left.mpr ?_
    intro z hz hh
    obtain ⟨y,_,rfl⟩ := mem_image.mp hh
    rcases mem_union.mp hz with ha|hc
    · obtain ⟨x,_,hx⟩ := mem_image.mp ha
      have := ((entry_inj (by omega) (by omega)).mp hx).1
      omega
    · obtain ⟨i,⟨_,hi⟩,x,hx⟩ := mem_core.mp hc
      exact hi.ne ((entry_inj (by omega) (by omega)).mp hx).1
  rw [halfSet,card_union_of_disjoint sep,front_card (by omega) (by omega),layer,
    card_image_of_injective _ (fun _ _ h ↦ ((entry_inj (by omega) (by omega)).mp h).2),
    upperHalf,card_image_of_injective _ (add_left_injective _),half_card]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  simp only [Nat.succ_sub_one,Nat.succ_mul]
  omega

private theorem carry {d : ℕ} [NeZero d] (hd : 1<d) (q : ℕ) (w : ZMod d) :
    entry q q w=entry q 0 (w+1) := by
  have h := entry_add q 0 0 w 1
  simpa [entry,ZMod.val_one'' (by omega : d≠1),add_comm] using h

theorem restricted_halfSet {e u : ℕ} (he : 2≤e) (hu : 0<u) :
    (restricted 2 (halfSet e u)).card=2*e*(2*u+1)-2 := by
  let q := 2*e
  have hq : q=2*e := rfl
  have hd : 3≤2*u+1 := by omega
  have hin (i : ℕ) (x : ZMod (2*u+1)) (hi : i≤e)
      (h₀ : i=0 → x∈half u) (h₁ : i=e → x∈upperHalf u) :
      entry q i x ∈ halfSet e u := (mem_halfSet (by omega)).mpr ⟨i,hi,x,h₀,h₁,rfl⟩
  have lower (x : ZMod (2*u+1)) (hx : x∈half u) := hin 0 x (by omega) (fun _ ↦ hx) (by omega)
  have mid (i : ℕ) (x : ZMod (2*u+1)) (h₀ : 0 < i) (h₁ : i < e) :=
    hin i x h₁.le (by omega) (by omega)
  have top : entry q e (u : ZMod (2*u+1)) ∈ halfSet e u := by
    apply hin _ _ le_rfl (by omega)
    exact fun _ ↦ mem_image.mpr ⟨0,zero_half _,zero_add _⟩
  have eq : restricted 2 (halfSet e u) = front q q (restricted 2 (half u)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_two.mp hz
      obtain ⟨i,hi,x,hx,hx',rfl⟩ := (mem_halfSet (by omega)).mp ha
      obtain ⟨j,hj,y,hy,hy',rfl⟩ := (mem_halfSet (by omega)).mp hb
      rw [entry_add]
      apply mem_union.mpr
      by_cases hl : i+j=0
      · obtain rfl : i=0 := by omega
        obtain rfl : j=0 := by omega
        exact Or.inl (mem_image_of_mem _ (mem_restricted_two.mpr
          ⟨x,hx rfl,y,hy rfl,fun e ↦ hab (e ▸ rfl),rfl⟩))
      by_cases ht : i+j=q
      · obtain rfl : i=e := by omega
        obtain rfl : j=i := by omega
        obtain ⟨a,hcapA,rfl⟩ := mem_image.mp (hx' rfl)
        obtain ⟨b,hcapB,rfl⟩ := mem_image.mp (hy' rfl)
        have hab' : a≠b := fun h ↦ hab (h ▸ rfl)
        have hz : (a+u)+(b+u)+1=a+b := by
          have zero : ((2*u+1 : ℕ) : ZMod (2*u+1))=0 := ZMod.natCast_self _
          push_cast at zero
          calc
            _ = (a+b)+(2*u+1) := by ring
            _ = _ := by rw [zero,add_zero]
        rw [ht,carry (by omega),hz]
        exact Or.inl (mem_image_of_mem _ (mem_restricted_two.mpr ⟨a,hcapA,b,hcapB,hab',rfl⟩))
      exact Or.inr (mem_core.mpr ⟨i+j,⟨by omega,by omega⟩,x+y,rfl⟩)
    · intro hz
      rcases mem_union.mp hz with hl|hm
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp hl
        obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_restricted_two.mp hw
        exact mem_restricted_two.mpr ⟨_,lower x hx,_,lower y hy,
          fun h ↦ hxy ((entry_inj (by omega) (by omega)).mp h).2,entry_add ..⟩
      obtain ⟨i,⟨hi,hi'⟩,w,rfl⟩ := mem_core.mp hm
      have pair {a b : ℕ} {x y : ZMod (2*u+1)} (ha : entry q a x∈halfSet e u)
          (hb : entry q b y∈halfSet e u) (ha' : a<q) (hb' : b<q)
          (hn : ¬(a=b ∧ x=y)) (hs : a+b=i) (hz : x+y=w) :
          entry q i w∈restricted 2 (halfSet e u) := by
        exact mem_restricted_two.mpr ⟨_,ha,_,hb,fun h ↦ hn ((entry_inj ha' hb').mp h),
          by rw [entry_add,hs,hz]⟩
      rcases lt_trichotomy i e with hi₁|rfl|hi₂
      · exact pair (lower _ (zero_half _)) (mid i w hi hi₁) (by omega) hi'
          (by omega) (by omega) (zero_add _)
      · obtain ⟨x,y,hxy,hz⟩ := full_pair hd w
        exact pair (mid 1 x (by omega) (by omega)) (mid (i-1) y (by omega) (by omega))
          (by omega) (by omega) (fun h ↦ hxy h.2) (by omega) hz
      · exact pair (mid (i-e) (w-u) (by omega) (by omega)) top (by omega) (by omega)
          (by omega) (by omega) (sub_add_cancel ..)
  rw [eq,front_card (by omega) le_rfl,half_sums hu,hq]
  have hs : 2*e-1+1=2*e := by omega
  have hm := congrArg (fun t ↦ t*(2*u+1)) hs
  simp only [Nat.add_mul,Nat.one_mul] at hm
  omega

end BajnokRestrictedMinimum
