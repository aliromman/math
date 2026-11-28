module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.NumberTheory.PrimeCounting
public import conjectures.ErdosSuranyi708.Pointwise.SieveCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset

def profileSum (N L d : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 (Nat.log 2 L),
    min N (L / 2 ^ j) * 2 ^ (Nat.log 2 L - (j - (d+1)))

def inactiveBound (N Q a b d : ℕ) : Prop :=
  Q + (a+b) * 2^(d+1) ≤ (d+2)*N

def activeBound (N L Q a b d : ℕ) : Prop :=
  let B := Nat.log 2 L
  2^(B+1)*Q + 2^B*(2*a+b)*2^(d+1) + 2 * profileSum N L d ≤ 2^(B+1)*(d+2)*N

/-- The two integer inequalities distinguish whether the prime 2 is active. -/
def BinaryBounds (N L Q a b : ℕ) : Prop :=
  (∃ d, inactiveBound N Q a b d) ∧ (∃ d, activeBound N L Q a b d)

def oddUnits (L y : ℕ) : ℕ :=
  ∑ p ∈ y.primesLE.erase 2, L.factorial.factorization p

/-- Each bound holds on the full range of lengths and prime cutoffs that it covers. -/
def TerminalBounds (L y : ℕ) : Prop :=
  ∃ N V Q a b : ℕ, N ≤ L - y.primeCounting ∧ L ≤ V ∧ oddUnits L y ≤ Q ∧
    L.primeCounting - y.primeCounting ≤ a ∧ (L/2).primeCounting - y.primeCounting ≤ b ∧
    BinaryBounds N V Q a b

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Finset

private lemma count_window_upper (x L d : ℕ) :
    ((window x L).filter (d ∣ ·)).card ≤ L/d+1 := by
  have eq : (window x L).filter (d ∣ ·) =
      ((Ioc 0 (x + L)).filter (d ∣ ·)) \ ((Ioc 0 x).filter (d ∣ ·)) := by
    ext n
    simp only [window, mem_filter, mem_Ioc, mem_sdiff]
    omega
  rw [eq, card_sdiff_of_subset, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]
  · have := Nat.add_div_le_div_add_div_add_one x L d
    generalize (x+L)/d = b at this ⊢
    generalize x/d = a at this ⊢
    generalize L/d = r at this ⊢
    omega
  · intro t ht
    simp only [mem_filter, mem_Ioc] at ht ⊢
    omega

/-- Removing a site of greatest valuation at each prime bounds all surviving prime-power counts. -/
theorem exists_bounded_levels (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (x L : ℕ) (hL : 0 < L) :
    ∃ T ⊆ window x L, L-P.card ≤ T.card ∧
      ∀ p ∈ P, ∀ j, (T.filter (p^j ∣ ·)).card ≤ L / p^j := by
  classical
  let I := window x L
  have hI : I.Nonempty := ⟨x+1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  choose a ha hmax using fun p : ℕ ↦ I.exists_max_image (fun t ↦ t.factorization p) hI
  let T := I \ P.image a
  have hT : T ⊆ I := sdiff_subset
  refine ⟨T,hT,?_, ?_⟩
  · have h := le_card_sdiff (P.image a) I
    have hh := card_image_le (f:=a) (s:=P)
    have hi : I.card = L := by simp [I,window]
    change L-P.card ≤ (I \ P.image a).card
    rw [hi] at h
    omega
  · intro p hp j
    have hk := count_window_upper x L (p^j)
    by_cases hem : (T.filter (p^j ∣ ·)).Nonempty
    · obtain ⟨b,hb⟩ := hem
      obtain ⟨hbT,hbd⟩ := mem_filter.mp hb
      have hbpos : b ≠ 0 := by
        have := (mem_Ioc.mp (hT hbT)).1
        omega
      have hapos : a p ≠ 0 := by have := (mem_Ioc.mp (ha p)).1; omega
      have had := ((hP p hp).pow_dvd_iff_le_factorization hapos).mpr
        (((hP p hp).pow_dvd_iff_le_factorization hbpos).mp hbd |>.trans (hmax p b (hT hbT)))
      have hh : insert (a p) (T.filter (p^j ∣ ·)) ⊆ I.filter (p^j ∣ ·) := by
        intro t ht
        rcases mem_insert.mp ht with rfl | ht'
        · exact mem_filter.mpr ⟨ha p,had⟩
        · obtain ⟨hm,hd⟩ := mem_filter.mp ht'
          exact mem_filter.mpr ⟨hT hm,hd⟩
      have hn : a p ∉ T.filter (p^j ∣ ·) := fun h ↦
        (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_image_of_mem a hp)
      have hc := card_le_card hh
      rw [card_insert_of_notMem hn] at hc
      change (I.filter (p^j ∣ ·)).card ≤ L/p^j+1 at hk
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem]
      simp

/-- The surviving exponents have a uniform upper bound. -/
theorem valuation_le_log {T : Finset ℕ} {L p t : ℕ} (hp : p.Prime) (ht : t ∈ T)
    (htpos : t ≠ 0) (hc : ∀ j, (T.filter (p^j ∣ ·)).card ≤ L / p^j) :
    t.factorization p ≤ Nat.log p L := by
  let j := t.factorization p
  have hd : p^j ∣ t := (hp.pow_dvd_iff_le_factorization htpos).mpr le_rfl
  have hh : 0 < (T.filter (p^j ∣ ·)).card := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hd⟩⟩
  exact Nat.le_log_of_pow_le hp.one_lt ((Nat.one_le_div_iff (pow_pos hp.pos j)).mp (hh.trans_le (hc j)))

/-- Counting the units at each level also allows a separate weight on that level. -/
theorem sum_levels {R : Type*} [AddCommMonoid R] (f : ℕ → R) (T : Finset ℕ) {p K : ℕ}
    (hp : p.Prime) (hpos : ∀ t ∈ T, t ≠ 0) (hb : ∀ t ∈ T, t.factorization p ≤ K) :
    (∑ t ∈ T, ∑ j ∈ Icc 1 (t.factorization p), f j) =
      ∑ j ∈ Icc 1 K, (T.filter (p^j ∣ ·)).card • f j := by
  classical
  calc
    _ = ∑ t ∈ T, ∑ j ∈ Icc 1 K, if p^j ∣ t then f j else 0 := by
      refine sum_congr rfl fun t ht ↦ ?_
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization (hpos t ht)]
      have := hb t ht
      omega
    _ = ∑ j ∈ Icc 1 K, ∑ t ∈ T, if p^j ∣ t then f j else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp only [←sum_filter,sum_const]

/-- The total valuation of the survivors does not exceed the valuation of L!. -/
theorem valuation_sum_le_factorial {T : Finset ℕ} {L p : ℕ} (hp : p.Prime)
    (hpos : ∀ t ∈ T, t ≠ 0) (hc : ∀ j, (T.filter (p^j ∣ ·)).card ≤ L / p^j) :
    ∑ t ∈ T, t.factorization p ≤ L.factorial.factorization p := by
  have he := sum_levels (fun _ ↦ (1:ℕ)) T hp hpos
    (fun t ht ↦ valuation_le_log hp ht (hpos t ht) hc)
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at he
  simp only [Nat.add_sub_cancel] at he
  rw [he, Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p L)), show Ico 1 (Nat.log p L).succ = Icc 1 (Nat.log p L) by ext j; simp]
  exact sum_le_sum fun j _ ↦ hc j

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Finset

private def primesAfter (y L : ℕ) := Nat.primesLE L \ Nat.primesLE y

private theorem mem_after {q y L : ℕ} : q ∈ primesAfter y L ↔ q.Prime ∧ y < q ∧ q ≤ L := by
  simp only [primesAfter,mem_sdiff,Nat.mem_primesLE]
  by_cases h : q.Prime
  · simp [h]; omega
  · simp [h]

private theorem count_after (y L : ℕ) : (primesAfter y L).card = L.primeCounting-y.primeCounting := by
  rcases le_total y L with h | h
  · rw [primesAfter,card_sdiff_of_subset (Nat.primesLE_mono h), Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  · simp [primesAfter,sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h),
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting h)]

private theorem exponent_at_prime (S : Finset ℕ) {q : ℕ} (hq : q.Prime) :
    (∑ p ∈ S, q.factorization p) = if q ∈ S then 1 else 0 := by
  rw [hq.factorization]
  simp [Finsupp.single_apply]

private theorem large_weight (S : Finset ℕ) {q y : ℕ} (hs : ∀ r ∈ S, r ≤ y)
    (hq : q.Prime) (h : y < q) : weight S q = 1 := by
  have hn : q ∉ S := fun hh ↦ h.not_ge (hs _ hh)
  simp [weight,exponent_at_prime _ hq,hn]

private theorem double_weight (S : Finset ℕ) {q y : ℕ} (hs : ∀ r ∈ S, r ≤ y)
    (hq : q.Prime) (h : y < q) : weight S (2*q) = if 2 ∈ S then 1/2 else 1 := by
  have hn : q ∉ S := fun hh ↦ h.not_ge (hs _ hh)
  simp only [weight,Nat.factorization_mul (by decide : 2 ≠ 0) hq.ne_zero,Finsupp.add_apply,
    sum_add_distrib,exponent_at_prime _ hq,hn,ite_false,add_zero,exponent_at_prime _ Nat.prime_two]
  split <;> simp

/-- Only a prime itself and its double can exceed the last prime cutoff below L. -/
theorem rough_sum (S : Finset ℕ) (y L : ℕ) (hy : 2 ≤ y) (hL : L < 3*y)
    (hs : ∀ p ∈ S, p ≤ y) :
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬∀ p ∈ t.primeFactors, p ≤ y), weight S t) =
      ((L.primeCounting-y.primeCounting : ℕ) : ℝ) +
        (if 2 ∈ S then (((L/2).primeCounting-y.primeCounting : ℕ):ℝ)/2
         else ((L/2).primeCounting-y.primeCounting : ℕ)) := by
  let A := primesAfter y L
  let B := primesAfter y (L/2)
  let C := B.image (fun q ↦ 2*q)
  have eq : (window 0 L).filter (fun t ↦ ¬∀ p ∈ t.primeFactors, p ≤ y) = A ∪ C := by
    ext t
    constructor
    · intro ht
      obtain ⟨hwin,hr⟩ := mem_filter.mp ht
      obtain ⟨hpos,hmax⟩ := mem_Ioc.mp hwin
      simp only [zero_add] at hmax
      push Not at hr
      obtain ⟨q,hq',hlarge⟩ := hr
      obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq'
      obtain ⟨k,rfl⟩ := hd
      have hk : k ≤ 2 := by
        by_contra! h
        have he := Nat.mul_le_mul_left q (show 3 ≤ k by omega)
        omega
      have hkn : k ≠ 0 := by rintro rfl; simp at hpos
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · exact mem_union_left _ (mem_after.mpr ⟨by simpa using hq,by simpa using hlarge,hmax⟩)
      · exact mem_union_right _ (mem_image.mpr
          ⟨q,mem_after.mpr ⟨hq,hlarge,by omega⟩,Nat.mul_comm ..⟩)
    · intro ht
      rcases mem_union.mp ht with h | h
      · obtain ⟨hq,hlarge,hbound⟩ := mem_after.mp h
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.pos,by simpa⟩,fun hsm ↦ hlarge.not_ge
          (hsm t (Nat.mem_primeFactors.mpr ⟨hq,dvd_rfl,hq.ne_zero⟩))⟩
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        obtain ⟨hp,hlarge,hbound⟩ := mem_after.mp hq
        have hpos : 0 < 2*q := by omega
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,by omega⟩,fun hsm ↦ hlarge.not_ge
          (hsm q (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left ..,hpos.ne'⟩))⟩
  have dj : Disjoint A C := by
    refine disjoint_left.mpr ?_
    intro t hA hC
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hC
    obtain ⟨hprime,hlarge,_⟩ := mem_after.mp hA
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp (dvd_mul_right 2 q)
    omega
  have prime_sum : (∑ q ∈ A, weight S q) = (A.card : ℝ) := by
    calc _ = ∑ _q ∈ A, (1:ℝ) := sum_congr rfl fun q hq ↦
           large_weight S hs (mem_after.mp hq).1 (mem_after.mp hq).2.1
         _ = _ := by simp
  have double_sum : (∑ t ∈ C, weight S t) = (B.card : ℝ)*(if 2 ∈ S then (1/2:ℝ) else 1) := by
    rw [show C = B.image (fun q ↦ 2*q) by rfl,sum_image (by intro a _ b _ h; change 2*a=2*b at h; omega)]
    calc _ = ∑ _q ∈ B, (if 2 ∈ S then (1/2:ℝ) else 1) :=
           sum_congr rfl fun q hq ↦ double_weight S hs (mem_after.mp hq).1 (mem_after.mp hq).2.1
         _ = _ := by simp
  rw [eq,sum_union dj,prime_sum,double_sum]
  change ((primesAfter y L).card : ℝ) + ((primesAfter y (L/2)).card : ℝ) * _ = _
  rw [count_after,count_after]
  split <;> ring

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Finset

private theorem two_pow_add_mul_half (m k : ℕ) :
    (2:ℝ)^(m+k) * (1/2:ℝ)^m = 2^k := by
  rw [pow_add,mul_comm ((2:ℝ)^m),mul_assoc, ←mul_pow]
  norm_num

private theorem tangent (d e : ℕ) :
    (d:ℝ)+2 ≤ (2:ℝ)^(d+1) * (1/2:ℝ)^e + e := by
  by_cases he : e≤d+1
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le he
    have hn (k : ℕ) : k+1 ≤ (2:ℕ)^k := by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    rw [hk,two_pow_add_mul_half]
    have hh : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast hn k
    have hk' : (d:ℝ)+1=e+k := by exact_mod_cast hk
    linarith
  · have h : (d:ℝ)+2 ≤ e := by exact_mod_cast (show d+2≤e by omega)
    have hnon : 0 ≤ (2:ℝ)^(d+1) * (1/2:ℝ)^e := by positivity
    linarith

private noncomputable def levelCost (d j : ℕ) : ℝ := (1/2:ℝ)^(j-(d+1))
private noncomputable def binaryCost (d u : ℕ) : ℝ := ∑ j ∈ Icc 1 u, levelCost d j

private lemma binaryCost_low {d u : ℕ} (hu : u≤d+1) : binaryCost d u = u := by
  have he : ∀ j ∈ Icc 1 u, levelCost d j = 1 := by
    intro j h
    simp [levelCost,Nat.sub_eq_zero_of_le ((mem_Icc.mp h).2.trans hu)]
  simp [binaryCost,sum_congr rfl he, Nat.card_Icc]

private lemma binaryCost_high (d k : ℕ) :
    binaryCost d (d+1+k) = (d:ℝ)+2 - (1/2:ℝ)^k := by
  induction k with
  | zero => rw [Nat.add_zero,binaryCost_low (le_refl _)]; push_cast; ring
  | succ k ih =>
    have he : binaryCost d (d+1+(k+1)) = binaryCost d (d+1+k)+levelCost d (d+1+(k+1)) := by
      unfold binaryCost
      rw [← Nat.add_assoc, sum_Icc_succ_top (by omega : 1≤d+1+k+1)]
    rw [he, ih, levelCost, Nat.add_sub_cancel_left, pow_succ]
    ring

private theorem binary_tangent (d u v : ℕ) :
    (d:ℝ)+2 ≤ (2:ℝ)^(d+1)*(1/2:ℝ)^(u+v) + v + binaryCost d u := by
  by_cases hu : u≤d+1
  · rw [binaryCost_low hu]
    have he := tangent d (u+v)
    push_cast at he
    linarith
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show d+1≤u by omega)
    rw [binaryCost_high]
    by_cases hv : v=0
    · subst v
      simp only [Nat.cast_zero, add_zero, pow_add (1/2:ℝ) (d+1) k, ←mul_assoc, ←mul_pow]
      norm_num
    · have hv' : (1:ℝ)≤v := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hv)
      have hk : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpos : 0 ≤ (2:ℝ)^(d+1) * (1/2:ℝ)^(d+1+k+v) := by positivity
      linarith

private lemma scaled_cost {B j d : ℕ} (h : j≤B) :
    (2:ℝ)^B * levelCost d j = 2^(B-(j-(d+1))) := by
  have he : j-(d+1)≤B := (Nat.sub_le ..).trans h
  have hh := two_pow_add_mul_half (j-(d+1)) (B-(j-(d+1)))
  rw [Nat.add_sub_of_le he] at hh
  exact hh

private lemma sum_binaryCost {T : Finset ℕ} {V d : ℕ} (hpos : ∀ t ∈ T, t ≠ 0)
    (hc : ∀ j, (T.filter (2^j ∣ ·)).card ≤ V/2^j) :
    (2:ℝ)^(Nat.log 2 V) * (∑ t ∈ T, binaryCost d (t.factorization 2)) ≤ profileSum T.card V d := by
  let B := Nat.log 2 V
  have he := sum_levels (levelCost d) T Nat.prime_two hpos
    (fun t ht ↦ valuation_le_log Nat.prime_two ht (hpos t ht) hc)
  unfold binaryCost
  rw [he,mul_sum,profileSum,Nat.cast_sum]
  apply sum_le_sum
  intro j hj
  have hj' := (mem_Icc.mp hj).2
  have hk : (T.filter (2^j ∣ ·)).card ≤ min T.card (V/2^j) :=
    le_min (card_le_card (filter_subset ..)) (hc j)
  have hh : 0 ≤ (2:ℝ)^(Nat.log 2 V -(j-(d+1))) := by positivity
  rw [nsmul_eq_mul, mul_left_comm, scaled_cost hj',Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh

private theorem inactive_estimate {T : Finset ℕ} {v : ℕ → ℕ} {Q a b d : ℕ}
    (hQ : ∑ t∈T, v t ≤ Q) (hb : inactiveBound T.card Q a b d) :
    (a:ℝ)+b ≤ ∑ t∈T, (1/2:ℝ)^(v t) := by
  have ht := sum_le_sum (s:=T) (fun t _ ↦ tangent d (v t))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum,←Nat.cast_sum] at ht
  have hQ' : (∑ t∈T, v t : ℕ) ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hh : (Q:ℝ) + (a+b)*(2:ℝ)^(d+1) ≤ (d+2)*T.card := by
    exact_mod_cast hb
  apply le_of_mul_le_mul_right (a:=((2:ℝ)^(d+1))) _ (by positivity)
  linarith only [ht,hQ',hh]

private theorem active_estimate {T : Finset ℕ} {v : ℕ → ℕ} {V Q a b d : ℕ}
    (hpos : ∀t∈T, t≠0) (hc : ∀j, (T.filter (2^j ∣ ·)).card ≤ V/2^j)
    (hQ : ∑ t∈T, v t ≤ Q) (hb : activeBound T.card V Q a b d) :
    (a:ℝ)+b/2 ≤ ∑ t∈T, (1/2:ℝ)^(t.factorization 2+v t) := by
  let r := (2:ℝ)^(Nat.log 2 V)
  let s := (2:ℝ)^(d+1)
  have hr : 0<r := by dsimp [r]; positivity
  have hs : 0<s := by dsimp [s]; positivity
  have ht := sum_le_sum (s:=T) (fun t _ ↦ binary_tangent d (t.factorization 2) (v t))
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ←mul_sum,←Nat.cast_sum] at ht
  change T.card * ((d:ℝ)+2) ≤ s * _ + _ + _ at ht
  have hQ' : (∑ t∈T, v t : ℕ) ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hC := sum_binaryCost (d:=d) hpos hc
  change r * _ ≤ _ at hC
  have hh : (2:ℝ)^(Nat.log 2 V+1)*(Q:ℝ) + r*(2*(a:ℝ)+b)*s +
      2*(profileSum T.card V d:ℝ) ≤ (2:ℝ)^(Nat.log 2 V+1)*(d+2)*T.card := by
    dsimp only [r,s]
    exact_mod_cast hb
  rw [pow_succ] at hh
  change r*2*(Q:ℝ) + r*(2*(a:ℝ)+b)*s+2*(profileSum T.card V d:ℝ) ≤ r*2*(d+2)*T.card at hh
  apply le_of_mul_le_mul_right (a:=(2*r*s)) _ (by positivity)
  have ht' := mul_le_mul_of_nonneg_left ht (by positivity:0≤2*r)
  have hQ'' := mul_le_mul_of_nonneg_left hQ' (by positivity:0≤2*r)
  linarith only [ht',hQ'',hh,hC]

/-- Integer valuation budgets give an explicit lower bound on the translated mass. -/
theorem mass_of_terminalBounds (S : Finset ℕ) (y x L : ℕ) (hS : ∀p∈S, p.Prime ∧ p≤y)
    (hy : 2≤y) (hL : 0<L) (bound : TerminalBounds L y) :
    ((L.primeCounting-y.primeCounting:ℕ):ℝ) +
      (if 2∈S then (((L/2).primeCounting-y.primeCounting:ℕ):ℝ)/2
       else (((L/2).primeCounting-y.primeCounting:ℕ):ℝ)) ≤ mass (weight S) x L := by
  classical
  obtain ⟨N,V,Q,a,b,hN,hV,hQ,ha,hb,⟨di,hi⟩,⟨da,hd⟩⟩ := bound
  obtain ⟨U,hUI,hNU,hc⟩ := exists_bounded_levels y.primesLE
    (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) x L hL
  rw [Nat.primesLE_card_eq_primeCounting] at hNU
  obtain ⟨T,hTU,hT⟩ := exists_subset_card_eq (hN.trans hNU)
  have hTI := hTU.trans hUI
  have hpos (t : ℕ) (ht : t∈T) : t≠0 := by have := (mem_Ioc.mp (hTI ht)).1; omega
  have hc' (p : ℕ) (hp : p∈y.primesLE) (j : ℕ) : (T.filter (p^j ∣ ·)).card ≤ L/p^j :=
    (card_le_card (filter_subset_filter _ hTU)).trans (hc p hp j)
  let O := S.erase 2
  let v := fun t : ℕ ↦ ∑ p∈O, t.factorization p
  have hsO : O ⊆ y.primesLE.erase 2 := by
    intro p hp
    obtain ⟨hne,hm⟩ := mem_erase.mp hp
    exact mem_erase.mpr ⟨hne,Nat.mem_primesLE.mpr ⟨(hS p hm).2,(hS p hm).1⟩⟩
  have hsum : ∑t∈T, v t ≤ Q := by
    unfold v
    rw [sum_comm]
    refine (sum_le_sum (fun p hp ↦ valuation_sum_le_factorial
      (hS p (mem_of_mem_erase hp)).1 hpos (hc' p (mem_of_mem_erase (hsO hp))))).trans ?_
    exact (sum_le_sum_of_subset hsO).trans hQ
  have htarget : (∑t∈T, weight S t) ≤ mass (weight S) x L :=
    sum_le_sum_of_subset_of_nonneg hTI (fun t _ _ ↦ weight_nonneg S t)
  have ha' : ((L.primeCounting-y.primeCounting:ℕ):ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (((L/2).primeCounting-y.primeCounting:ℕ):ℝ) ≤ b := by exact_mod_cast hb
  by_cases hmem : 2∈S
  · rw [ite_eq_left hmem]
    have h2 : 2∈y.primesLE := Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩
    have hav := active_estimate (V:=V) (v:=v) hpos (fun j ↦ (hc' 2 h2 j).trans
      (Nat.div_le_div_right hV)) hsum (by simpa [hT] using hd)
    have he (t : ℕ) : (1/2:ℝ)^(t.factorization 2+v t) = weight S t := by
      rw [weight, ← sum_erase_add S (fun p ↦ t.factorization p) hmem, Nat.add_comm]
    simp_rw [he] at hav
    linarith
  · rw [ite_eq_right hmem]
    have hav := inactive_estimate (v:=v) hsum (by simpa [hT] using hi)
    have he (t : ℕ) : (1/2:ℝ)^(v t) = weight S t := by simp [weight,v,O,erase_eq_of_notMem hmem]
    simp_rw [he] at hav
    linarith

end ErdosSuranyi708.GeometricSieve
