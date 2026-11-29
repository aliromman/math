module

public import conjectures.BajnokRestrictedMinimum.Pairs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace BajnokRestrictedMinimum
open Finset BajnokRestrictedInverse

private noncomputable def character {h : ℕ} [NeZero h] (c x : ZMod h) : ℂ :=
  ZMod.stdAddChar (c*x)

private theorem character_add {h : ℕ} [NeZero h] (c x y : ZMod h) :
    character c (x+y)=character c x*character c y := by
  simp only [character,mul_add,AddChar.map_add_eq_mul]

private theorem intersection_bound {h : ℕ} [NeZero h] {I : Finset (ZMod h)} {z : ZMod h}
    (hf : ∀ x∈I, x+x=z) : I.card≤2*(h/2+1)-h := by
  rcases I.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · simp
  have alt {x : ZMod h} (hx : x∈I) : x=y ∨ 2*(x-y).val=h := by
    have ht : (x-y)+(x-y)=0 := by
      calc
        _ = (x+x)-(y+y) := by ring
        _ = 0 := by rw [hf x hx,hf y hy,sub_self]
    simpa only [sub_eq_zero] using (ZMod.neg_eq_self_iff _).mp (neg_eq_iff_add_eq_zero.mpr ht)
  by_cases he : 2∣h
  · have hs : I⊆{y,((h/2 : ℕ) : ZMod h)+y} := by
      intro x hx
      rcases alt hx with rfl|hh
      · simp
      · have hv : (x-y).val=h/2 := by omega
        have hw := congrArg (Nat.cast : ℕ → ZMod h) hv
        rw [ZMod.natCast_zmod_val] at hw
        simp [(sub_eq_iff_eq_add).mp hw]
    have := (card_le_card hs).trans card_le_two
    omega
  · have hc := (card_le_one (s:=I)).mpr (fun a ha b hb ↦ by
      have ha' : a=y := (alt ha).resolve_right (by rintro hh; exact he ⟨_,hh.symm⟩)
      have hb' : b=y := (alt hb).resolve_right (by rintro hh; exact he ⟨_,hh.symm⟩)
      exact ha'.trans hb'.symm)
    omega

private theorem missing_character {h : ℕ} [NeZero h] {C : Finset (ZMod h)}
    (hc : C.card=h/2+1) (c : ZMod h) {z : ZMod h} (hz : z∉restricted 2 C) :
    (∑ x∈C, character c (x+x))+(character c z)^2*(∑ x∈C, character c (-x + -x)) =
      (∑ x : ZMod h, character c (x+x))+((2*(h/2+1)-h : ℕ) : ℂ)*character c z := by
  let R := C.image (z-·)
  have hinj : Function.Injective (fun x : ZMod h ↦ z-x) := fun _ _ hh ↦ sub_right_inj.mp hh
  have hcard : R.card=C.card := card_image_of_injective _ hinj
  have fixed (x : ZMod h) (hx : x∈C∩R) : x+x=z := by
    obtain ⟨hC,hR⟩ := mem_inter.mp hx
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hR
    have hsum : x+y=z := (sub_eq_iff_eq_add.mp hyx).symm
    by_contra! hn
    exact hz (mem_restricted_two.mpr ⟨x,hC,y,hy,fun h ↦ hn (h ▸ hsum),hsum⟩)
  have cap := intersection_bound fixed
  have cards := card_union_add_card_inter C R
  have hU := (C∪R).card_le_univ
  rw [ZMod.card] at hU
  rw [hcard,hc] at cards
  have hi : (C∩R).card=2*(h/2+1)-h := by omega
  have hu : C∪R=univ := eq_univ_of_card _ (by rw [ZMod.card]; omega)
  have identity := sum_union_inter (s₁:=C) (s₂:=R) (f:=fun x ↦ character c (x+x))
  have intersection : (∑ x∈C∩R, character c (x+x))=((2*(h/2+1)-h : ℕ) : ℂ)*character c z := by
    calc
      _ = ∑ _∈C∩R, character c z := sum_congr rfl (fun x hx ↦ by rw [fixed x hx])
      _ = _ := by rw [sum_const,hi,nsmul_eq_mul]
  have imageSum : (∑ x∈R, character c (x+x))=(character c z)^2*∑ x∈C, character c (-x + -x) := by
    rw [show R=C.image (z-·) from rfl,sum_image hinj.injOn,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [show (z-x)+(z-x)=(z+z)+(-x + -x) by ring,character_add,character_add,pow_two]
  rw [hu,intersection,imageSum] at identity
  exact identity.symm

private theorem character_roots {F G U l x y : ℂ} (hx : F+x^2*G=U+l*x)
    (hy : F+y^2*G=U+l*y) (hne : x≠y) : G*(x+y)=l := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hx-hy

/-- At size floor(h/2)+1, at most two residues are missing from the restricted sumset. -/
theorem half_cap_lower {h : ℕ} [NeZero h] {C : Finset (ZMod h)} (hc : C.card=h/2+1) :
    h≤(restricted 2 C).card+2 := by
  by_contra! small
  have many : 2<((restricted 2 C)ᶜ).card := by rw [card_compl,ZMod.card]; omega
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp many
  have inject : Function.Injective (character (1 : ZMod h)) := by
    intro a b he
    exact ZMod.injective_stdAddChar (by simpa only [character,one_mul] using he)
  have eqn {a : ZMod h} (ha : a∈(restricted 2 C)ᶜ) := missing_character hc 1 (mem_compl.mp ha)
  have p := character_roots (eqn hx) (eqn hy) (inject.ne hxy)
  have q := character_roots (eqn hx) (eqn hz) (inject.ne hxz)
  have hn : (∑ a∈C, character 1 (-a + -a))≠0 := by
    intro hzero
    rw [hzero,zero_mul] at p
    have hp : 0<2*(h/2+1)-h := by omega
    exact (Nat.cast_ne_zero.mpr hp.ne') p.symm
  exact hyz (inject (add_left_cancel (mul_left_cancel₀ hn (p.trans q.symm))))

/-- In a cyclic group of order a power of two, at most one sum is missing. -/
theorem half_cap_two_power {h j : ℕ} {C : Finset (ZMod h)} (hc : C.card=h/2+1)
    (he : h=2^j) : h≤(restricted 2 C).card+1 := by
  subst h
  have hn : (2^j : ℕ)≠0 := pow_ne_zero _ (by decide)
  let _ : NeZero (2^j) := ⟨hn⟩
  by_contra! small
  have many : 1<((restricted 2 C)ᶜ).card := by rw [card_compl,ZMod.card]; omega
  obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp many
  have cancel (c : ZMod (2^j)) (he : (c+c)*x=(c+c)*y) : c*x=c*y := by
    have u := missing_character hc c (mem_compl.mp hx)
    have v := missing_character hc c (mem_compl.mp hy)
    have twice (z : ZMod (2^j)) : character c z ^ 2 = ZMod.stdAddChar ((c+c)*z) := by
      rw [add_mul,AddChar.map_add_eq_mul,pow_two]; rfl
    rw [twice,he,←twice] at u
    have eql := add_left_cancel (u.symm.trans v)
    have hp : 0<2*((2^j)/2+1)-(2^j) := by omega
    exact ZMod.injective_stdAddChar (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne') eql)
  have desc (i : ℕ) : (2 : ZMod (2^j))^i*x=2^i*y → x=y := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro he
      apply ih
      apply cancel
      simpa only [pow_succ,mul_two] using he
  have zero : (2 : ZMod (2^j))^j=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^j))
  exact hxy (desc j (by rw [zero,zero_mul,zero_mul]))

/-- Allow any cap with floor(l/2)+1 points in any subgroup of order l.
It wins precisely when l is even, two inner sums are missing, and the pair is a winning lift. -/
theorem half_cap_iff {l b r q : ℕ} [NeZero l] [NeZero b]
    (hh : 3≤l*b) (hr : 0<r) (hq : 2*r<q)
    {C : Finset (ZMod l)} (hc : C.card=l/2+1) :
    let t := r*(l*b)+l/2
    (restricted 2 (stack q r (layer b 0 C))).card < prediction (l*b*q) (t+1) ↔
      2∣l ∧ (restricted 2 C).card+2=l ∧ WinningLift (l*b*q) t := by
  let s := l/2
  let t := r*(l*b)+s
  let n := l*b*q
  have hb := NeZero.pos b
  have hB : (layer b 0 C).Nonempty := by rw [←card_pos,card_layer hb,hc]; omega
  dsimp only
  rw [restricted_stack hh hr (by omega) hB,card_stack hq,restricted_layer_zero hb,
    card_layer hb,Nat.mul_assoc]
  change 2*(r*(l*b))+(restricted 2 C).card < prediction n (t+1) ↔ _
  have lower := half_cap_lower hc
  have line : prediction n (t+1)≤2*t-1 := by unfold prediction; split <;> omega
  constructor
  · intro win
    have short := win.trans_le line
    have hls : l=2*s := by dsimp [t,s] at short ⊢; omega
    have hsum : (restricted 2 C).card+2=l := by dsimp [t,s] at short hls; omega
    have hl : 2∣l := ⟨s,hls⟩
    have eq : 2*(r*(l*b))+(restricted 2 C).card=2*t-2 := by dsimp [t]; omega
    have he : 2∣s := by
      by_contra hn
      have hne : 2∣n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hl b) q
      have hae : 2∣r*(l*b) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hl b) r
      have hme : 2∣t+1 := by dsimp [t]; omega
      have cap : prediction n (t+1)≤2*t-2 := by
        rw [prediction,ite_eq_left (Or.inl ⟨hne,hme⟩)]
        exact (min_le_right ..).trans (by omega)
      omega
    have hs : 0<s := by have := NeZero.pos l; omega
    obtain ⟨j,d,hd,hfac⟩ := Nat.exists_eq_two_pow_mul_odd hs.ne'
    have hd' : d≠1 := by
      rintro rfl
      rw [Nat.mul_one] at hfac
      have hp : l=2^(j+1) := by calc
        l = 2*s := hls
        _ = 2^(j+1) := by rw [hfac,pow_succ]; ring
      have bound := half_cap_two_power hc hp
      omega
    have hdsize : 3≤d := by obtain ⟨a,ha⟩ := hd; omega
    refine ⟨hl,hsum,⟨s,b,r,q,hs,he,⟨d,hdsize,hd,hfac ▸ dvd_mul_left ..⟩,hb,hr,hq,?_,?_⟩,
      eq ▸ win⟩
    · rw [←hls]
    · calc
        t = r*((2*s)*b)+s := by rw [←hls]
        _ = _ := by ring
  · rintro ⟨hl,hsum,_,win⟩
    have hls : l=2*s := by dsimp [s]; omega
    change 2*t-2<prediction n (t+1) at win
    dsimp [t] at win ⊢
    omega

theorem halfCaps_iff_winningLift (n t : ℕ) : HasWinningHalfCap n t ↔ WinningLift n t := by
  constructor
  · rintro ⟨l,b,r,q,hh,C,hr,hq,rfl,rfl,hc,hw⟩
    have hpos : 0<l*b := by omega
    let _ : NeZero l := ⟨(Nat.pos_of_mul_pos_right hpos).ne'⟩
    let _ : NeZero b := ⟨(Nat.pos_of_mul_pos_left hpos).ne'⟩
    exact ((half_cap_iff hh hr hq hc).mp hw).2.2
  · intro hw
    obtain ⟨s,b,r,q,hs,he,ho,hb,hr,hq,rfl,rfl⟩ := hw.1
    obtain ⟨C,hc,hR⟩ := half_seed hs he ho
    let _ : NeZero (2*s) := ⟨by omega⟩
    let _ : NeZero b := ⟨hb.ne'⟩
    have hh : 3≤(2*s)*b := by
      obtain ⟨d,hd,_,hdv⟩ := ho
      have := Nat.le_of_dvd hs hdv
      have hmul := Nat.mul_le_mul_left (2*s) hb
      rw [Nat.mul_one] at hmul
      omega
    have hhalf : (2*s)/2=s := by omega
    have ht : (2*r*b+1)*s=r*((2*s)*b)+(2*s)/2 := by rw [hhalf]; ring
    rw [ht] at hw ⊢
    have size : C.card=(2*s)/2+1 := by rwa [hhalf]
    exact ⟨2*s,b,r,q,hh,C,hr,hq,rfl,rfl,size,(half_cap_iff hh hr hq size).mpr
      ⟨dvd_mul_right ..,by omega,hw⟩⟩

/-- The original coset construction, with every choice of half-plus-one cap allowed. -/
theorem halfCapClassification : HalfCapClassification := fun n t ht ↦
  (halfCaps_iff_winningLift n t).trans (liftClassification n t ht)

end BajnokRestrictedMinimum
