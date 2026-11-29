module

public import conjectures.BajnokRestrictedMinimum.FamilyStatement
public import conjectures.BajnokRestrictedMinimum.HalfSet
public import conjectures.BajnokRestrictedMinimum.Divisors
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring

@[expose] public section
namespace BajnokRestrictedMinimum
open Finset BajnokRestrictedInverse

theorem minimum_le_of_set {n m : ℕ} {A : Finset (ZMod n)} (ha : A.card=m) :
    restrictedMinimum n m ≤ (restricted 2 A).card :=
  csInf_le (OrderBot.bddBelow _) ⟨A,ha,rfl⟩

private theorem minimizing_cap {h b : ℕ} [NeZero h] (hc : b≤h) :
    ∃ C : Finset (ZMod h), C.card=b ∧ (restricted 2 C).card=restrictedMinimum h b := by
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq
    (show b≤(univ : Finset (ZMod h)).card by simpa using hc)
  exact Nat.sInf_mem (show Set.Nonempty {k | ∃ S : Finset (ZMod h), S.card=b ∧
    (restricted 2 S).card=k} from ⟨_,T,hT,rfl⟩)

/-- The minimum within the class of stacks, for any subgroup order and any cap size. -/
theorem exists_stack_lt_iff {h q r b : ℕ} [NeZero h] (hh : 3≤h) (hr : 0<r)
    (hq : 2*r<q) (hb : 0<b) (hc : b≤h) (B : ℕ) :
    (∃ C : Finset (ZMod h), C.card=b ∧ (restricted 2 (stack q r C)).card<B) ↔
      2*r*h+restrictedMinimum h b<B := by
  have count {C : Finset (ZMod h)} (hC : C.card=b) :
      (restricted 2 (stack q r C)).card=2*r*h+(restricted 2 C).card := by
    rw [restricted_stack hh hr (by omega) (card_pos.mp (hC ▸ hb)),card_stack hq]
  constructor
  · rintro ⟨C,hC,hlt⟩
    rw [count hC] at hlt
    exact (Nat.add_le_add_left (minimum_le_of_set hC) _).trans_lt hlt
  · intro hlt
    obtain ⟨C,hC,hmin⟩ := minimizing_cap hc
    exact ⟨C,hC,by rwa [count hC,hmin]⟩

/-- The best cap gives an upper bound for the unrestricted choice of an input set. -/
theorem restrictedMinimum_stack_le {h q r b : ℕ} (hh : 3≤h) (hr : 0<r)
    (hq : 2*r<q) (hb : 0<b) (hc : b≤h) :
    restrictedMinimum (h*q) (r*h+b) ≤ 2*r*h+restrictedMinimum h b := by
  let _ : NeZero h := ⟨by omega⟩
  obtain ⟨C,hC,hw⟩ := (exists_stack_lt_iff hh hr hq hb hc _).mpr
    (Nat.lt_succ_self (2*r*h+restrictedMinimum h b))
  apply (minimum_le_of_set ((card_stack (by omega : r<q) C).trans (by rw [hC]))).trans
  exact Nat.le_of_lt_succ hw

theorem half_seed {s : ℕ} (hs : 0<s) (hv : 2∣s)
    (ho : ∃ d, 3≤d ∧ Odd d ∧ d∣s) :
    ∃ C : Finset (ZMod (2*s)), C.card=s+1 ∧ (restricted 2 C).card=2*s-2 := by
  obtain ⟨d,hd,⟨u,rfl⟩,⟨e,rfl⟩⟩ := ho
  have he : 2≤e := by
    by_contra! h
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;> simp at hs hv
  have order : 2*((2*u+1)*e)=(2*u+1)*(2*e) := by ring
  rw [order]
  exact ⟨halfSet e u,(card_halfSet (by omega) u).trans (by ring),
    (restricted_halfSet he (by omega)).trans (by rw [Nat.mul_comm (2*e)])⟩

private theorem not_power_of_odd_divisor {t : ℕ} (ho : ∃ d, 3≤d ∧ Odd d ∧ d∣t) :
    ¬ ∃ k : ℕ, t+1=2^k+1 := by
  rintro ⟨k,hk⟩
  obtain ⟨d,hd,⟨u,rfl⟩,hdv⟩ := ho
  rw [show t=2^k by omega] at hdv
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdv
  cases i with
  | zero => simp at hi; omega
  | succ i => rw [pow_succ] at hi; omega

/-- For a set with 2t−2 sums, the exceptional branch and the ordinary minimum
are the two independent tests for a strict improvement. -/
theorem shortfall_iff {n t : ℕ} (ht : t<n) (h₀ : 2≤t) (hn : 2∣n) (he : 2∣t)
    (ho : ∃ d, 3≤d ∧ Odd d ∧ d∣t) :
    2*t-2 < prediction n (t+1) ↔
      ¬2*t∣n ∧ ∀ d, d∣n → 2*(t%d)≤d+1 := by
  have hodd : ¬2∣t+1 := by omega
  have normal := not_power_of_odd_divisor ho
  have h₁ : 2*(t+1)-2=2*t := by omega
  have h₂ : 2*(t+1)-3=2*t-1 := by omega
  have h₃ : 2*(t+1)-4=2*t-2 := by omega
  simp only [prediction,hn,hodd,h₁,h₂,h₃,normal,and_false,false_or,not_false_eq_true,and_true]
  by_cases h : 2*t∣n
  · simp [h,lt_min_iff]
  · rw [ite_eq_right h,lt_min_iff,←ordinary_remainder_iff ht]
    omega

/-- Bajnok's cap can be placed in a subgroup of any multiple of its order.
There are exactly two missing residues in its last sum coset within the seed subgroup. -/
theorem halfSetFamily : HalfSetFamily := by
  intro s b r q hs he ho hb hr hq
  dsimp only
  let h := 2*s*b
  let k := 2*r*b+1
  let t := k*s
  let _ : NeZero (2*s) := ⟨by omega⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  obtain ⟨C,hC,hR⟩ := half_seed hs he ho
  let B := layer b 0 C
  have hB : B.card=s+1 := (card_layer hb C).trans hC
  have hBR : (restricted 2 B).card=2*s-2 := by
    rw [show B=layer b 0 C from rfl,restricted_layer_zero hb,card_layer hb,hR]
  have hh : 3≤h := by
    have := Nat.mul_le_mul_right (2*s) hb
    dsimp [h]; rw [Nat.mul_comm]; omega
  have hBne := card_pos.mp (show 0<B.card by omega)
  have htc : r*h+s=t := by dsimp [h,k,t]; ring
  have hdb : (2*s)*k=2*t := by dsimp [t]; ring
  have ht : t<h*q := by
    have hle := Nat.mul_le_mul_right h (show r+1≤q by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q h] at hle
    have hsub : 2*s≤h := by simpa [h] using Nat.mul_le_mul_left (2*s) hb
    omega
  have acc : 2*t∣h*q ↔ k∣q := by
    have cop : k.Coprime b :=
      (Nat.coprime_mul_right_add_left 1 b (2*r)).mpr (Nat.coprime_one_left b)
    rw [←hdb,show h*q=(2*s)*(b*q) by dsimp [h]; ring,
      Nat.mul_dvd_mul_iff_left (by omega),cop.dvd_mul_left]
  have hcard : (stack q r B).card=t+1 := by
    rw [card_stack (by omega : r<q) B,hB]
    change r*h+(s+1)=t+1
    omega
  have hsum : (restricted 2 (stack q r B)).card=2*t-2 := by
    rw [restricted_stack hh hr (by omega) hBne,card_stack hq,hBR]
    rw [Nat.mul_assoc]; omega
  refine ⟨stack q r B,hcard,hsum,?_⟩
  change _ < prediction (h*q) (t+1) ↔ _
  have hn : 2∣h*q := by exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 s) b) q
  have hv : 2∣t := dvd_mul_of_dvd_right he k
  have hodd : ∃ d, 3≤d ∧ Odd d ∧ d∣t := by
    obtain ⟨d,hd,hod,hds⟩ := ho
    exact ⟨d,hd,hod,dvd_mul_of_dvd_right hds k⟩
  rw [hsum,shortfall_iff ht (by omega) hn hv hodd,acc]

/-- A divisor of 2t leaves remainder zero or a half divisor on division of t. -/
theorem remainder_of_dvd_double {t d : ℕ} (hd : 0<d) (h : d∣2*t) :
    2*(t%d)≤d := by
  have decomp : 2*(t%d)+d*(2*(t/d))=2*t := by
    calc
      _ = 2*(t%d+d*(t/d)) := by ring
      _ = _ := by rw [Nat.mod_add_div]
  have hh : d∣2*(t%d) :=
    (Nat.dvd_add_iff_left (dvd_mul_right d _)).mpr (decomp ▸ h)
  obtain ⟨j,hj⟩ := hh
  have hm := Nat.mod_lt t hd
  by_contra! hc
  have htwo : 2≤j := by
    by_contra! h'
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> simp at hj <;> omega
  have hbig := Nat.mul_le_mul_left d htwo
  rw [Nat.mul_two] at hbig
  omega

/-- For a rough quotient, divisors smaller than 2t−1 all come from h. -/
theorem rough_remainders {t h q : ℕ} (hh : 0<h) (hq : 0<q) (dh : h∣2*t)
    (hrough : 2*t-2<q.minFac) : ∀ d, d∣h*q → 2*(t%d)≤d+1 := by
  intro d hd
  have hdpos := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hh hq)
  by_cases hbig : 2*t-2<d
  · have := Nat.mod_le t d; omega
  · have cop := Nat.coprime_of_lt_minFac hdpos.ne' (by omega : d<q.minFac)
    exact (remainder_of_dvd_double hdpos ((cop.symm.dvd_mul_right.mp hd).trans dh)).trans (by omega)

/-- An infinite family for each even s with an odd divisor larger than one.
Every quotient with no prime factor below 2t−1 works. -/
theorem rough_family {s r q : ℕ} (hs : 0<s) (he : 2∣s)
    (ho : ∃ d, 3≤d ∧ Odd d ∧ d∣s) (hr : 0<r) (hq : 1<q)
    (hrough : 2*((2*r+1)*s)-2<q.minFac) :
    let t := (2*r+1)*s
    ∃ A : Finset (ZMod ((2*s)*q)), A.card=t+1 ∧
      (restricted 2 A).card=2*t-2 ∧ prediction ((2*s)*q) (t+1)=2*t-1 ∧
      restrictedMinimum ((2*s)*q) (t+1)<prediction ((2*s)*q) (t+1) := by
  dsimp only
  let k := 2*r+1
  let t := k*s
  have hk : 3≤k := by dsimp [k]; omega
  have ht : k≤t := by simpa [t] using Nat.mul_le_mul_left k hs
  have hsmall : k<q.minFac := by change 2*t-2<q.minFac at hrough; omega
  have hq' := hsmall.trans_le (Nat.minFac_le (by omega))
  have hn : ¬k∣q := fun h ↦ hsmall.not_ge (Nat.minFac_le_of_dvd (by omega) h)
  have hd : 2*s∣2*t := ⟨k,by dsimp [t]; ring⟩
  have data := halfSetFamily s 1 r q hs he ho (by decide) hr (by dsimp [k] at hq'; omega)
  dsimp only at data
  rw [Nat.mul_one (2*s),Nat.mul_one (2*r)] at data
  obtain ⟨A,hA,hR,iff⟩ := data
  have win := iff.mpr ⟨hn,rough_remainders (by omega) (by omega) hd hrough⟩
  have cap : prediction (2*s*q) (t+1)≤2*t-1 := by unfold prediction; split <;> omega
  have value : prediction (2*s*q) (t+1)=2*t-1 := by
    change (restricted 2 A).card=2*t-2 at hR
    change (restricted 2 A).card<prediction (2*s*q) (t+1) at win
    omega
  exact ⟨A,hA,hR,value,(minimum_le_of_set hA).trans_lt win⟩

/-- For these input sizes, counterexamples occur in arbitrarily large prime-index groups. -/
theorem unbounded_family {s r : ℕ} (hs : 0<s) (he : 2∣s)
    (ho : ∃ d, 3≤d ∧ Odd d ∧ d∣s) (hr : 0<r) (N : ℕ) :
    ∃ p, N≤p ∧ p.Prime ∧ restrictedMinimum (2*s*p) ((2*r+1)*s+1) <
      prediction (2*s*p) ((2*r+1)*s+1) := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max N (2*((2*r+1)*s)+1))
  have hlarge := (le_max_right N _).trans hp
  obtain ⟨_,_,_,_,hwin⟩ := rough_family hs he ho hr hprime.one_lt
    (by rw [hprime.minFac_eq]; omega)
  exact ⟨p,(le_max_left ..).trans hp,hprime,hwin⟩

/-- The input sizes t+1 of the construction are exactly those for which t is even
and its odd part has at least two prime factors, counted with multiplicity. -/
theorem input_sizes_iff (t : ℕ) :
    (∃ s b r : ℕ, 0<s ∧ 2∣s ∧ (∃ d, 3≤d ∧ Odd d ∧ d∣s) ∧
      0<b ∧ 0<r ∧ t=(2*r*b+1)*s) ↔
    ∃ a u v : ℕ, 0<a ∧ 0<u ∧ 0<v ∧ t=(2*a)*(2*u+1)*(2*v+1) := by
  constructor
  · rintro ⟨s,b,r,hs,he,⟨d,hd,⟨u,rfl⟩,e,rfl⟩,hb,hr,rfl⟩
    have hEven : 2∣e :=
      (Nat.prime_two.dvd_mul.mp he).resolve_left (by rintro ⟨j,hj⟩; omega)
    obtain ⟨a,rfl⟩ := hEven
    refine ⟨a,u,r*b,?_,by omega,Nat.mul_pos hr hb,by ring⟩
    by_contra! h
    simp [show a=0 by omega] at hs
  · rintro ⟨a,u,v,ha,hu,hv,rfl⟩
    let s := (2*a)*(2*u+1)
    refine ⟨s,1,v,Nat.mul_pos (by omega) (by omega),dvd_mul_of_dvd_left (dvd_mul_right ..) _,
      ⟨2*u+1,by omega,⟨u,rfl⟩,dvd_mul_left ..⟩,by decide,hv,?_⟩
    dsimp [s]
    ring

/-- If the least prime factor of the quotient is at least 2t, every ordinary sumset
has at least 2t elements when h divides 2t. -/
theorem rough_ordinary_ge {t h q : ℕ} (ht : t<h*q) (dh : h∣2*t)
    (hrough : 2*t≤q.minFac) : 2*t ≤ ordinaryMinimum (h*q) (t+1) := by
  apply (ordinary_ge_iff ht).mpr
  intro d hd
  have hdpos := Nat.pos_of_dvd_of_pos hd (by omega : 0<h*q)
  by_cases hbig : 2*t≤d
  · exact hbig.trans (by simp [divisorValue,Nat.add_mul])
  · have cop := Nat.coprime_of_lt_minFac hdpos.ne' (by omega : d<q.minFac)
    have := remainder_of_dvd_double hdpos ((cop.symm.dvd_mul_right.mp hd).trans dh)
    have := divisorValue_balance t d
    omega

end BajnokRestrictedMinimum
