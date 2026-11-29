module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.NumberTheory.PrimeCounting
public import conjectures.ErdosSuranyi708.Pointwise.SieveCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-! The primes and twice-primes that survive a cutoff, and the valuations they carry. -/

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset

def oddUnits (L y : ℕ) : ℕ :=
  ∑ p ∈ y.primesLE.erase 2, L.factorial.factorization p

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
