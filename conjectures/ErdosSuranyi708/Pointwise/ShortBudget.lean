module

public import conjectures.ErdosSuranyi708.Pointwise.Parity

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve.Short
open Finset

/-- Extend a bound for the binary weight by one binary digit at each step. -/
def digits (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,n => f n
  | h+1,n => (3*2^(h+1))*(n/2+n%2) + digits f h (n/2)

abbrev upper := digits (fun n ↦ min (3*n) (2*(n+1)))
abbrev lower := digits (2*·)

private theorem binary_step (n : ℕ) :
    mass (weight {2}) 0 n = (n/2:ℕ) + mass (weight {2}) 0 (n/2)/2 + (n%2:ℕ) := by
  have hd : n=2*(n/2)+n%2 := by omega
  have hr : n%2<2 := Nat.mod_lt _ (by decide)
  generalize n/2=q, n%2=r at *
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · simp [hd,even_mass]
  · rw [hd,mass_add_one,zero_add,odd_weight,even_mass]; push_cast; ring

private theorem even_window (x q : ℕ) :
    mass (weight {2}) x (2*q) = q+mass (weight {2}) (x/2) q/2 := by
  have even (a : ℕ) : weight {2} (2*(a+1)) = weight {2} (a+1)/2 := by
    rw [weight_mul _ (by decide) (by omega)]
    simp [weight,Nat.prime_two.factorization]; ring
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,mass_add_one,mass_add_one,ih,mass_add_one (weight {2}) (x/2) q]
    by_cases h : x%2=0
    · rw [show x+(2*q+1)+1=2*(x/2+q+1) by omega,
        show x+2*q+1=2*(x/2+q)+1 by omega,even,odd_weight]
      push_cast; ring
    · rw [show x+(2*q+1)+1=2*(x/2+q+1)+1 by omega,
        show x+2*q+1=2*(x/2+q+1) by omega,even,odd_weight]
      push_cast; ring

/-- Every interval of length L contains at least the initial binary mass of length L−1. -/
theorem preceding_mass (x L : ℕ) :
    mass (weight {2}) 0 (L-1) ≤ mass (weight {2}) x L := by
  induction L using Nat.strong_induction_on generalizing x with
  | ind L ih =>
    by_cases ho : L%2=1
    · have hd : L=2*(L/2)+1 := by omega
      have hs := (discrepancy_singleton Nat.prime_two x L).1
      unfold discrepancy at hs
      rw [hd,mass_add_one (weight {2}) 0,zero_add,odd_weight] at hs
      rw [show L-1=2*(L/2) by omega]
      nth_rw 2 [hd]
      linarith
    by_cases hz : L=0
    · simp [hz]
    let q := L/2-1
    have hd : L=2*(q+1) := by dsimp [q]; omega
    have hh := ih (q+1) (by dsimp [q]; omega) (x/2)
    rw [Nat.add_one_sub_one] at hh
    rw [hd,show 2*(q+1)-1=2*q+1 by omega,mass_add_one,zero_add,odd_weight,
      even_mass,even_window]
    push_cast
    linarith

private theorem reflected_weight {b t : ℕ} (ht : 0<t) (hu : t<2^b) :
    weight {2} (2^b-t) = weight {2} t := by
  have step {a d : ℕ} (ha : 0<a) (hd : 0<d) (hs : a+d=2^b) :
      a.factorization 2 ≤ d.factorization 2 := by
    have hdiv := Nat.ordProj_dvd a 2
    have hpow : 2^(a.factorization 2) ≤ 2^b :=
      (Nat.le_of_dvd ha hdiv).trans (by omega)
    have he := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
    have h := Nat.dvd_sub (pow_dvd_pow (2:ℕ) he) hdiv
    rw [←hs,Nat.add_sub_cancel_left] at h
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp h
  have eq := (step (a:=2^b-t) (d:=t) (by omega) ht (by omega)).antisymm
    (step ht (by omega) (by omega))
  simp [weight,eq]

/-- A window ending at a power of two gives the sharp lower bound up to 2⁻ᵇ. -/
theorem mass_ending_at_power {L b : ℕ} (hl : 0<L) (hb : L≤2^b) :
    mass (weight {2}) (2^b-L) L = mass (weight {2}) 0 (L-1)+(1/2:ℝ)^b := by
  have he := mass_add_one (weight {2}) (2^b-L) (L-1)
  rw [show L-1+1=L by omega,show 2^b-L+(L-1)+1=2^b by omega,
    weight_prime_pow Nat.prime_two,ite_eq_left (mem_singleton_self 2)] at he
  rw [he,add_left_inj]
  unfold mass
  have ht : 2^b-L+L=2^b := Nat.sub_add_cancel hb
  have hl' : L-1+1=L := by omega
  refine sum_bij' (fun t _ ↦ 2^b-t) (fun t _ ↦ 2^b-t) ?_ ?_ ?_ ?_ ?_ <;>
    intro t hm <;> obtain ⟨ha,hc⟩ := mem_Ioc.mp hm
  · exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · omega
  · omega
  · exact (reflected_weight (b:=b) (t:=t) (by omega) (by omega)).symm

private theorem digit_bounds (h n : ℕ) :
    lower h n ≤ (3*2^h:ℝ)*mass (weight {2}) 0 n ∧
    (3*2^h:ℝ)*mass (weight {2}) 0 n ≤ upper h n := by
  induction h generalizing n with
  | zero =>
    obtain ⟨hl,hu⟩ := initial_parity n
    have ht : mass (weight {2}) 0 n ≤ n := by
      calc
        _ ≤ ∑ _t∈window 0 n, (1:ℝ) := sum_le_sum fun t _ ↦ weight_le_one _ _
        _ = _ := by simp [window]
    simp only [upper,lower,digits,pow_zero,mul_one,Nat.cast_min,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat,le_min_iff]
    exact ⟨by linarith,by linarith,by linarith⟩
  | succ h ih =>
    obtain ⟨hl,hu⟩ := ih (n/2)
    simp only [upper,lower,digits] at hl hu ⊢
    rw [binary_step n]
    push_cast
    rw [pow_succ]
    constructor <;> linarith only [hl,hu]

theorem lower_mean (h n : ℕ) : 2*2^h*n ≤ lower h n := by
  induction h generalizing n with
  | zero => simp [lower,digits]
  | succ h ih =>
    have hb := ih (n/2)
    have hn : n=2*(n/2)+n%2 := by omega
    change _ ≤ 3*2^(h+1)*(n/2+n%2)+lower h (n/2)
    calc
      _ ≤ 3*2^(h+1)*(n/2+n%2)+2*2^h*(n/2) := by
        conv_lhs => rw [hn]
        rw [pow_succ]; ring_nf; omega
      _ ≤ _ := Nat.add_le_add_left hb _

theorem upper_mean (h n : ℕ) : upper h n ≤ 2*2^h*(n+1) := by
  induction h generalizing n with
  | zero => simp [upper,digits]
  | succ h ih =>
    have hb := ih (n/2)
    have hn : n=2*(n/2)+n%2 := by omega
    change 3*2^(h+1)*(n/2+n%2)+upper h (n/2) ≤ _
    calc
      _ ≤ 3*2^(h+1)*(n/2+n%2)+2*2^h*(n/2+1) := Nat.add_le_add_left hb _
      _ ≤ 2*2^(h+1)*(n+1) := by
        conv_rhs => rw [hn]
        have he : 2^h*(n%2)≤2^h := by
          simpa using Nat.mul_le_mul_left (2^h) (show n%2≤1 by omega)
        rw [pow_succ]; ring_nf at he ⊢; omega

/-- The clipped cost of one odd prime. -/
def cost (L k p : ℕ) := ∑ j∈Icc 1 (k+1), upper 3 ((L-1)/p^j+1)

def total (L k z : ℕ) := ∑ p∈z.primesLE.erase 2, cost L k p

private theorem level_upper (B : Finset ℕ) (hB : B=∅ ∨ B={2}) {p : ℕ}
    (hp : p.Prime) (hne : p≠2) (x L j : ℕ) :
    (if 2∈B then (24:ℝ) else 16)*
      (∑ t∈window x L, if p^j ∣ t then weight B t else 0) ≤ upper 3 ((L-1)/p^j+1) := by
  rw [level_mass B hB hp hne]
  let l := (x+L)/p^j-x/p^j
  let n := (L-1)/p^j+1
  have hl : l≤n := by
    by_cases h₀ : L=0
    · simp [l,n,h₀]
    have h := quotient_lengths x (L-1) L (pow_pos hp.pos j) (Or.inr (by omega))
    rcases h with h|h <;> dsimp [l,n] <;> omega
  have hu := (digit_bounds 3 n).2
  norm_num1 at hu
  rcases hB with rfl|rfl
  · simp only [notMem_empty,ite_false,mass,weight,Finset.sum_empty,pow_zero,sum_const,
      window,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul,mul_one]
    have hm := (initial_parity n).1
    change 16*(l:ℝ) ≤ upper 3 n
    linarith [show (l:ℝ)≤n by exact_mod_cast hl]
  · simp only [mem_singleton,ite_true]
    have hshift := (discrepancy_singleton Nat.prime_two (x/p^j) l).2
    have hm : mass (weight {2}) 0 l ≤ mass (weight {2}) 0 n :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.add_le_add_left hl 0))
        (fun t _ _ ↦ weight_nonneg _ t)
    unfold discrepancy at hshift
    change 24*mass (weight {2}) (x/p^j) l ≤ upper 3 n
    linarith only [hm,hshift,hu]

private theorem scaled_line (S : Finset ℕ) (x L y k : ℕ) (hS : ∀p∈S, p.Prime ∧ p≤y) :
    ((k:ℝ)+1)*(lower 3 (L-1):ℝ) ≤
      (if 2∈S then (24:ℝ) else 16)*(2:ℝ)^k*mass (weight S) x L + total L k y := by
  let B : Finset ℕ := if 2∈S then {2} else ∅
  let c : ℝ := if 2∈S then 24 else 16
  have hB : B=∅ ∨ B={2} := by dsimp [B]; split <;> simp
  have hc : 0≤c := by dsimp [c]; split <;> norm_num
  have hb : 2∈B ↔ 2∈S := by dsimp [B]; split <;> simp_all
  have hbL := (digit_bounds 3 (L-1)).1
  norm_num1 at hbL
  have hbase : (lower 3 (L-1):ℝ) ≤ c*mass (weight B) x L := by
    by_cases h : 2∈S
    · have hs := preceding_mass x L
      simp only [c,B,h,ite_true]
      linarith only [hs,hbL]
    · simp only [c,B,h,ite_false,mass,weight,sum_empty,pow_zero,sum_const,window,Nat.card_Ioc,
        Nat.add_sub_cancel_left,nsmul_eq_mul,mul_one]
      by_cases hz : L=0
      · simp [hz,lower,digits]
      have he : ((L-1:ℕ):ℝ)+1=L := by exact_mod_cast (show L-1+1=L by omega)
      linarith only [hbL,(initial_parity (L-1)).2,he]
  have hline := mul_le_mul_of_nonneg_left (parity_line S x L k (fun p hp ↦ (hS p hp).1)) hc
  change c*(_*mass (weight B) x L) ≤ c*(_*mass (weight S) x L+_) at hline
  have hcost {p : ℕ} (hp : p∈S.erase 2) :
      ∑ j∈Icc 1 (k+1), c*(∑ t∈window x L, if p^j∣t then weight B t else 0) ≤ cost L k p := by
    simp only [cost,Nat.cast_sum]
    apply sum_le_sum
    intro j _
    simpa only [hb,c] using level_upper B hB (hS p (mem_of_mem_erase hp)).1 (mem_erase.mp hp).1 x L j
  have hagg := sum_le_sum (fun p hp ↦ hcost (p:=p) hp)
  simp only [←mul_sum] at hagg
  have hsub : S.erase 2 ⊆ y.primesLE.erase 2 := erase_subset_erase _ (fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(hS p hp).2,(hS p hp).1⟩)
  have ht : (∑ p∈S.erase 2, (cost L k p:ℝ)) ≤ total L k y := by
    exact_mod_cast sum_le_sum_of_subset (f:=cost L k) hsub
  have hk := mul_le_mul_of_nonneg_left hbase (by positivity : (0:ℝ)≤k+1)
  change _ ≤ c*(2:ℝ)^k*mass (weight S) x L+_
  linarith only [hline,hagg,ht,hk]

/-- Twice the rough source mass, with the prime 2 active. -/
def rough (L y : ℕ) := 2*(L.primeCounting-y.primeCounting)+((L/2).primeCounting-y.primeCounting)

/-- The price includes every odd prime up to the cutoff and every rough source past it. -/
def price (L k y : ℕ) := 12*2^k*rough L y + total L k y

/-- Use one supporting line, or add two consecutive lines. -/
inductive Support | pair | two | three

def Support.combine (s : Support) (f : ℕ → ℕ) : ℕ :=
  match s with
  | .pair => f 1+f 2
  | .two => f 2
  | .three => f 3

def Support.coeff (s : Support) := 12*s.combine (2^·)
def Support.rank (s : Support) := s.combine (·+1)
def Support.charge (s : Support) (L z : ℕ) := s.combine (total L · z)
def Support.price (s : Support) (L z : ℕ) := s.coeff*rough L z+s.charge L z

private theorem crossed_cost {L p : ℕ} (k : ℕ) (h₂ : 3≤p) (h₃ : L<3*p) :
    cost L k p = upper 3 ((L-1)/p+1)+24*k := by
  have hsq : L<p^2 := lt_of_lt_of_le h₃ (by nlinarith only [h₂])
  have hI : 1∈Icc 1 (k+1) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have h := (sum_erase_add (Icc 1 (k+1)) (fun j ↦ upper 3 ((L-1)/p^j+1)) hI).symm
  rw [cost,h,pow_one]
  have hh : (∑ j∈(Icc 1 (k+1)).erase 1,upper 3 ((L-1)/p^j+1)) =
      ∑ _j∈(Icc 1 (k+1)).erase 1,24 := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    have hd := hsq.trans_le (Nat.pow_le_pow_right (by omega : 0<p)
      (by have := (mem_Icc.mp hj).1; omega : 2≤j))
    rw [Nat.div_eq_of_lt ((Nat.sub_le L 1).trans_lt hd)]
    rfl
  rw [hh,sum_const,nsmul_eq_mul,card_erase_of_mem hI,Nat.card_Icc]
  simp only [Nat.cast_id,Nat.succ_sub_one]
  omega

private theorem support_step (s : Support) {L z : ℕ} (hz : 2≤z)
    (h₃ : L<3*(z+1)) (hL : z+1≤L) : s.price L (z+1) ≤ s.price L z := by
  have hset := Nat.primesLE_succ z
  by_cases hp : (z+1).Prime
  · rw [ite_eq_left hp] at hset
    have hn : z+1∉z.primesLE := fun h ↦ (Nat.not_succ_le_self z) (Nat.le_of_mem_primesLE h)
    have hc : (z+1).primeCounting = z.primeCounting+1 := by
      simp only [←Nat.primesLE_card_eq_primeCounting,hset,card_insert_of_notMem hn]
    have ht (k : ℕ) : total L k (z+1) = cost L k (z+1)+total L k z := by
      simp [total,hset,erase_insert_of_ne (show z+1≠2 by omega),hn]
    have hg := crossed_cost (L:=L) (p:=z+1) (h₂:=by omega) (h₃:=h₃)
    have hπ := Nat.monotone_primeCounting hL
    rw [hc] at hπ
    let q := (L-1)/(z+1)
    have hq : q<3 := (Nat.div_lt_iff_lt_mul (by omega : 0<z+1)).mpr ((Nat.sub_le L 1).trans_lt h₃)
    have hu : upper 3 (q+1)≤60 := by interval_cases q <;> decide
    by_cases half : z+1≤L/2
    · have hh := Nat.monotone_primeCounting half
      rw [hc] at hh
      cases s <;> simp only [Support.price,Support.charge,Support.combine,Support.coeff,rough,ht,hg,hc] <;>
        dsimp only [q] at hu <;> norm_num1 <;> omega
    · have hq' : q<2 := (Nat.div_lt_iff_lt_mul (by omega : 0<z+1)).mpr (by omega)
      have hu' : upper 3 (q+1)≤36 := by interval_cases q <;> decide
      cases s <;> simp only [Support.price,Support.charge,Support.combine,Support.coeff,rough,ht,hg,hc] <;>
        dsimp only [q] at hu' <;> norm_num1 <;> omega
  · rw [ite_eq_right hp] at hset
    cases s <;> simp [Support.price,Support.charge,Support.combine,Support.coeff,rough,total,
      ←Nat.primesLE_card_eq_primeCounting,hset]

/-- Past one third of the length, each prime removes enough source weight to pay its charge. -/
theorem Support.antitone (s : Support) {L z y : ℕ} (hz : 2≤z) (h₃ : L<3*(z+1))
    (hzy : z≤y) (hy : y≤L) : s.price L y ≤ s.price L z := by
  induction y,hzy using Nat.le_induction with
  | base => exact le_rfl
  | succ y h ih => exact (support_step s (by omega) (by omega) hy).trans (ih (by omega))

private theorem window_of_price {S : Finset ℕ} {x L y k : ℕ} (hS : ∀p∈S, p.Prime ∧ p≤y)
    (hp : y.Prime) (h3 : L<3*y) (h : price L k y ≤ (k+1)*lower 3 (L-1)) :
    (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  rw [show (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) = _ from
    rough_sum S y L hp.two_le h3 (fun p hp ↦ (hS p hp).2)]
  have H := scaled_line S x L y k hS
  have ha := Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.div_le_self L 2)) y.primeCounting
  have ha' : (((L/2).primeCounting-y.primeCounting:ℕ):ℝ) ≤ ((L.primeCounting-y.primeCounting:ℕ):ℝ) := by exact_mod_cast ha
  have hR : (12:ℝ)*(2:ℝ)^k*(2*((L.primeCounting-y.primeCounting:ℕ):ℝ)+
      (((L/2).primeCounting-y.primeCounting:ℕ):ℝ)) + total L k y ≤
      ((k:ℝ)+1)*lower 3 (L-1) := by
    dsimp [price,rough] at h
    exact_mod_cast h
  by_cases hmem : 2∈S <;> simp only [hmem,ite_true,ite_false] at H ⊢
  · apply le_of_mul_le_mul_left (a:=24*(2:ℝ)^k) _ (by positivity)
    linarith only [H,hR]
  · apply le_of_mul_le_mul_left (a:=16*(2:ℝ)^k) _ (by positivity)
    have hb := mul_le_mul_of_nonneg_left ha' (by positivity : 0≤(2:ℝ)^k)
    linarith only [H,hR,hb,show 0 ≤ (2:ℝ)^k*((L.primeCounting-y.primeCounting:ℕ):ℝ) by positivity]

theorem Support.window (s : Support) {S : Finset ℕ} {x L y : ℕ} (hS : ∀p∈S, p.Prime ∧ p≤y)
    (hp : y.Prime) (h₃ : L<3*y) (h : s.price L y ≤ s.rank*lower 3 (L-1)) :
    (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  cases s with
  | two => exact window_of_price (k:=2) hS hp h₃ h
  | three => exact window_of_price (k:=3) hS hp h₃ h
  | pair =>
    have he : Short.price L 1 y≤2*lower 3 (L-1) ∨ Short.price L 2 y≤3*lower 3 (L-1) := by
      simp only [Support.price,Support.charge,Support.coeff,Support.rank,Support.combine] at h
      dsimp only [Short.price]
      norm_num1 at h ⊢
      omega
    obtain h|h := he
    · exact window_of_price (k:=1) hS hp h₃ h
    · exact window_of_price (k:=2) hS hp h₃ h

end ErdosSuranyi708.GeometricSieve.Short
