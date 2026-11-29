module

public import conjectures.ErdosSuranyi708.Pointwise.ShortBudget

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve.Short
open Finset Nat

/-!
Every interval of length `L` has 2-adic weight at least the weight of `1, …, L−1`.
Capping odd exponents at 3, or at 2 when `L = 7`, makes the last-cofactor comparison
one inequality at the cutoff `max(2, ⌊L/3⌋)`.
-/

private theorem primeCounting_succ (n : ℕ) :
    (n + 1).primeCounting = n.primeCounting + if (n + 1).Prime then 1 else 0 := by
  simpa [primeCounting, primeCounting'] using count_succ (p := Nat.Prime) (n + 1)

private theorem upperBase_mono : Monotone fun n => min (3 * n) (2 * (n + 1)) := by
  intro a b hab
  exact le_min ((min_le_left _ _).trans (Nat.mul_le_mul_left _ hab))
    ((min_le_right _ _).trans (by omega))

private theorem digits_mono {f : ℕ → ℕ} (hf : Monotone f) (h : ℕ) : Monotone (digits f h) := by
  induction h with
  | zero => simpa [digits] using hf
  | succ h ih =>
    intro a b hab
    simp only [digits]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (ih (Nat.div_le_div_right hab))

private theorem upper_mono (h : ℕ) : Monotone (upper h) :=
  digits_mono upperBase_mono h

/-- Odd powers still charged when exponents above 3 are discarded. -/
private def clip (L p : ℕ) : ℕ :=
  upper 3 ((L - 1) / p + 1) + upper 3 ((L - 1) / p ^ 2 + 1) + upper 3 ((L - 1) / p ^ 3 + 1)

private theorem sum_Icc_three (f : ℕ → ℕ) : ∑ j ∈ Icc 1 3, f j = f 1 + f 2 + f 3 := by
  have h3 : Icc 1 3 = insert 3 (Icc 1 2) := by ext j; simp; omega
  have h2 : Icc 1 2 = insert 2 {1} := by ext j; simp; omega
  simp [h3, h2, sum_insert]
  omega

private theorem clip_cost (L p : ℕ) : clip L p = cost L 2 p := by
  rw [clip, cost, sum_Icc_three]
  simp [pow_one, pow_two]

private theorem clip_mono (L p : ℕ) : clip L p ≤ clip (L + 1) p := by
  unfold clip
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_ <;>
    exact upper_mono 3 (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) _)

private def rise (L p : ℕ) : ℕ := clip (L + 1) p - clip L p

private theorem div_pred {m p : ℕ} (hd : ¬p ∣ m) : m / p = (m - 1) / p := by
  cases m with
  | zero => rfl
  | succ m => simpa using succ_div_of_not_dvd hd

private theorem rise_zero {L p : ℕ} (_hp : p.Prime) (hd : ¬p ∣ L) : rise L p = 0 := by
  have hpow {j : ℕ} (hj : 0 < j) : ¬p ^ j ∣ L := fun h =>
    hd (dvd_trans (dvd_pow_self p (Nat.ne_of_gt hj)) h)
  have h1 := div_pred hd
  have h2 := div_pred (hpow (by decide : 0 < 2))
  have h3 := div_pred (hpow (by decide : 0 < 3))
  simp [rise, clip, h1, h2, h3]

private def divAll (n p : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if 0 < p ∧ n % p = 0 then divAll (n / p) p fuel else n

private theorem divAll_mul {n p fuel : ℕ} (hp : 1 < p) (hn : 0 < n) (hf : n < p ^ fuel) :
    ∃ k ≤ fuel, divAll n p fuel * p ^ k = n ∧ ¬p ∣ divAll n p fuel := by
  induction fuel generalizing n with
  | zero =>
    simp only [pow_zero] at hf
    omega
  | succ fuel ih =>
    unfold divAll
    split_ifs with hcond
    · obtain ⟨_, hmod⟩ := hcond
      have hd : p ∣ n := dvd_of_mod_eq_zero hmod
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      have hf' : n / p < p ^ fuel := by
        by_contra hle
        have hmul : p * p ^ fuel ≤ p * (n / p) := Nat.mul_le_mul_left _ (not_lt.mp hle)
        have hle' : p * p ^ fuel ≤ n := hmul.trans (Nat.mul_div_le n p)
        have hlt : n < p * p ^ fuel := by simpa [pow_succ, Nat.mul_comm] using hf
        exact absurd hle' (not_le.mpr hlt)
      obtain ⟨k, hk, hmul, hnd⟩ := ih hpos hf'
      refine ⟨k + 1, by omega, ?_, hnd⟩
      calc
        divAll (n / p) p fuel * p ^ (k + 1) = divAll (n / p) p fuel * p ^ k * p := by
          rw [pow_succ, Nat.mul_assoc]
        _ = n / p * p := by rw [hmul]
        _ = n := Nat.div_mul_cancel hd
    · have hd : ¬p ∣ n := fun hd => hcond ⟨by omega, (dvd_iff_mod_eq_zero).mp hd⟩
      exact ⟨0, by omega, by simp, hd⟩

private theorem square_le {m n : ℕ} (hm : 1 ≤ m) (hs : m * m ≤ n) : m ≤ n := by
  simpa using (Nat.mul_le_mul_left m hm).trans hs

/-- The odd primes through 97. Every composite below `97²` has a factor in this list. -/
private def odds : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private theorem odds_set : odds.toFinset = (range 98).filter fun p => p.Prime ∧ 2 < p := by
  decide +kernel

private theorem odds_nodup : odds.Nodup := by
  decide

private theorem odds_prime {p : ℕ} (hp : p ∈ odds) : p.Prime ∧ 2 < p ∧ p < 98 := by
  have hmem : p ∈ odds.toFinset := List.mem_toFinset.mpr hp
  rw [odds_set] at hmem
  obtain ⟨hr, hP, h2⟩ := mem_filter.mp hmem
  exact ⟨hP, h2, mem_range.mp hr⟩

private def divideOut (n : ℕ) : List ℕ → ℕ
  | [] => n
  | p :: ps => divideOut (if n % p = 0 then divAll n p 9 else n) ps

private def tally (L a n : ℕ) : List ℕ → ℕ
  | [] => if 1 < n ∧ n ≤ a then rise L n else 0
  | p :: ps =>
    if n % p = 0 then
      (if p ≤ a then rise L p else 0) + tally L a (divAll n p 9) ps
    else tally L a n ps

private theorem below_pow9 {n p : ℕ} (hn : n < 9216) (hp : 3 ≤ p) : n < p ^ 9 := by
  have h3 : 9216 < 3 ^ 9 := by decide
  exact hn.trans (h3.trans_le (Nat.pow_le_pow_left hp 9))

private theorem divideOut_spec {n : ℕ} (ps : List ℕ) (hn : 0 < n) (hU : n < 9216)
    (hps : ∀ p ∈ ps, p.Prime) (h3 : ∀ p ∈ ps, 3 ≤ p) :
    ∃ t, divideOut n ps * t = n ∧ (∀ q, q.Prime → q ∣ t → q ∈ ps) ∧
      ∀ q ∈ ps, ¬q ∣ divideOut n ps := by
  induction ps generalizing n with
  | nil =>
    refine ⟨1, by simp [divideOut], ?_, ?_⟩
    · intro q hq hd
      rw [Nat.dvd_one] at hd
      subst hd
      exact absurd hq (by decide : ¬(1 : ℕ).Prime)
    · intro q hq
      simp at hq
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hp3 : 3 ≤ p := h3 p (by simp)
    rw [divideOut]
    by_cases hd : n % p = 0
    · simp only [hd, ite_true]
      obtain ⟨k, _, hmul, hnd⟩ := divAll_mul (by omega) hn (below_pow9 hU hp3)
      have hpos : 0 < divAll n p 9 := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0, zero_mul] at hmul
        exact hn.ne' hmul.symm
      have hlt : divAll n p 9 < 9216 :=
        lt_of_le_of_lt (Nat.le_of_dvd hn ⟨p ^ k, hmul.symm⟩) hU
      obtain ⟨t, ht, hfac, hfree⟩ := ih hpos hlt (fun q hq => hps q (by simp [hq]))
        (fun q hq => h3 q (by simp [hq]))
      refine ⟨t * p ^ k, ?_, ?_, ?_⟩
      · rw [← Nat.mul_assoc, ht, hmul]
      · intro q hq hqd
        rcases (hq.dvd_mul).mp hqd with hqt | hqp
        · exact List.mem_cons_of_mem p (hfac q hq hqt)
        · have heq : q = p := (prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
          simp [List.mem_cons, heq]
      · intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · intro hd'
          exact hnd (dvd_trans hd' ⟨t, ht.symm⟩)
        · exact hfree q hq
    · simp only [hd, ite_false]
      obtain ⟨t, ht, hfac, hfree⟩ := ih hn hU (fun q hq => hps q (by simp [hq]))
        (fun q hq => h3 q (by simp [hq]))
      refine ⟨t, ht, ?_, ?_⟩
      · intro q hq hqd
        exact List.mem_cons_of_mem p (hfac q hq hqd)
      · intro q hq hdq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hd ((dvd_iff_mod_eq_zero).mp (dvd_trans hdq ⟨t, ht.symm⟩))
        · exact hfree q hq hdq

private theorem tally_eq {L a n : ℕ} (ps : List ℕ) (hn : 0 < n) (hU : n < 9216)
    (hps : ∀ p ∈ ps, p.Prime) (h3 : ∀ p ∈ ps, 3 ≤ p) (hnd : ps.Nodup) :
    tally L a n ps = (∑ p ∈ ps.toFinset.filter fun p => p ∣ n ∧ p ≤ a, rise L p) +
      (if 1 < divideOut n ps ∧ divideOut n ps ≤ a then rise L (divideOut n ps) else 0) := by
  induction ps generalizing n with
  | nil =>
    simp [tally, divideOut, List.toFinset_nil]
    rfl
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hp3 : 3 ≤ p := h3 p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have h3' : ∀ q ∈ ps, 3 ≤ q := fun q hq => h3 q (List.mem_cons_of_mem _ hq)
    rw [List.nodup_cons] at hnd
    rw [tally, divideOut]
    by_cases hd : n % p = 0
    · simp only [hd, ite_true]
      obtain ⟨k, _, hmul, _⟩ := divAll_mul (by omega) hn (below_pow9 hU hp3)
      set n' := divAll n p 9
      have hpos : 0 < n' := by
        have : n' ≠ 0 := fun h => by simp [n', h] at hmul; omega
        omega
      have hlt : n' < 9216 := lt_of_le_of_lt (Nat.le_of_dvd hn ⟨p ^ k, hmul.symm⟩) hU
      rw [ih hpos hlt hps' h3' hnd.2]
      have hiff {q : ℕ} (hq : q ∈ ps) : q ∣ n ↔ q ∣ n' := by
        have hqP := hps' q hq
        have hne : q ≠ p := fun eq => hnd.1 (eq ▸ hq)
        constructor
        · intro hqd
          rcases (hqP.dvd_mul).mp (by rwa [← hmul] at hqd) with hqn | hqp
          · exact hqn
          · exact absurd ((prime_dvd_prime_iff_eq hqP hp).mp (hqP.dvd_of_dvd_pow hqp)) hne
        · intro hqd
          exact hmul ▸ hqd.mul_right _
      by_cases hle : p ≤ a
      · have hnin : p ∉ ps.toFinset.filter (fun q => q ∣ n' ∧ q ≤ a) :=
          fun hmem => hnd.1 (List.mem_toFinset.mp (mem_filter.mp hmem).1)
        have hhead : p ∈ ((p :: ps).toFinset.filter fun q => q ∣ n ∧ q ≤ a) := by
          refine mem_filter.mpr ⟨?_, dvd_of_mod_eq_zero hd, hle⟩
          rw [List.mem_toFinset, List.mem_cons]
          exact Or.inl rfl
        have hset : ((p :: ps).toFinset.filter fun q => q ∣ n ∧ q ≤ a) =
            insert p (ps.toFinset.filter fun q => q ∣ n' ∧ q ≤ a) := by
          ext q
          constructor
          · intro hq
            have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
            have hdq := (mem_filter.mp hq).2.1
            have hqle := (mem_filter.mp hq).2.2
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact mem_insert_self _ _
            · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨List.mem_toFinset.mpr hmem,
                (hiff hmem).mp hdq, hqle⟩))
          · intro hq
            rw [mem_insert] at hq
            rcases hq with rfl | hq
            · exact hhead
            · have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
              have hdq := (mem_filter.mp hq).2.1
              have hqle := (mem_filter.mp hq).2.2
              refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hmem),
                (hiff hmem).mpr hdq, hqle⟩
        rw [hset, sum_insert hnin]
        simp [hle]
        omega
      · have hset : ((p :: ps).toFinset.filter fun q => q ∣ n ∧ q ≤ a) =
            ps.toFinset.filter fun q => q ∣ n' ∧ q ≤ a := by
          ext q
          constructor
          · intro hq
            have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
            have hdq := (mem_filter.mp hq).2.1
            have hqle := (mem_filter.mp hq).2.2
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact absurd hqle hle
            · exact mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, (hiff hmem).mp hdq, hqle⟩
          · intro hq
            have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
            have hdq := (mem_filter.mp hq).2.1
            have hqle := (mem_filter.mp hq).2.2
            refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hmem),
              (hiff hmem).mpr hdq, hqle⟩
        rw [hset]
        simp [hle]
    · simp only [hd, ite_false]
      rw [ih hn hU hps' h3' hnd.2]
      have hset : ((p :: ps).toFinset.filter fun q => q ∣ n ∧ q ≤ a) =
          ps.toFinset.filter fun q => q ∣ n ∧ q ≤ a := by
        ext q
        constructor
        · intro hq
          have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
          have hdq := (mem_filter.mp hq).2.1
          have hqle := (mem_filter.mp hq).2.2
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact absurd hdq (by simpa [dvd_iff_mod_eq_zero] using hd)
          · exact mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, hdq, hqle⟩
        · intro hq
          have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
          have hdq := (mem_filter.mp hq).2.1
          have hqle := (mem_filter.mp hq).2.2
          exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hmem), hdq, hqle⟩
      rw [hset]

attribute [irreducible] divAll divideOut tally

private theorem cofactor_prime {n : ℕ} (hn : 0 < n) (hU : n < 9216) (h2 : ¬2 ∣ n) :
    divideOut n odds = 1 ∨
      (divideOut n odds).Prime ∧ 97 < divideOut n odds ∧ divideOut n odds ∣ n := by
  obtain ⟨t, ht, _, hfree⟩ := divideOut_spec odds hn hU (fun p hp => (odds_prime hp).1)
    (fun p hp => (odds_prime hp).2.1)
  set m := divideOut n odds
  have hfac : ∀ q, q.Prime → q ∣ m → 97 < q := by
    intro q hq hqd
    have hqn : q ∣ n := dvd_trans hqd ⟨t, ht.symm⟩
    by_contra hle
    have h2q : 2 < q := by
      rcases hq.eq_two_or_odd with h | h
      · exact absurd (h ▸ hqn) h2
      · exact Nat.lt_of_le_of_ne hq.two_le (by rintro rfl; simp at h)
    have hmem : q ∈ odds.toFinset := by
      rw [odds_set, mem_filter, mem_range]
      exact ⟨by omega, hq, h2q⟩
    exact hfree q (List.mem_toFinset.mp hmem) hqd
  rcases eq_or_ne m 1 with h1 | h1
  · exact Or.inl h1
  · have hm : 1 < m := by
      have hpos : 0 < m := Nat.pos_of_dvd_of_pos ⟨t, ht.symm⟩ hn
      exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hpos) h1.symm
    have hsq : m < 97 * 97 := by
      have hm' : m ≤ n := Nat.le_of_dvd hn ⟨t, ht.symm⟩
      have h97 : 9216 < 97 * 97 := by decide
      exact lt_of_le_of_lt hm' (Nat.lt_trans hU h97)
    have hprime : m.Prime := by
      rw [prime_def_le_sqrt]
      refine ⟨by omega, ?_⟩
      intro r hr hs hd
      rw [le_sqrt] at hs
      have hr' : r < 97 := by
        by_contra hle
        have : 97 * 97 ≤ r * r := Nat.mul_le_mul (le_of_not_gt hle) (le_of_not_gt hle)
        exact absurd this (not_le.mpr (lt_of_le_of_lt hs hsq))
      obtain ⟨q, hq, hqd⟩ := exists_prime_and_dvd (by omega : r ≠ 1)
      have hqm : q ∣ m := hqd.trans hd
      have hqr : q ≤ r := Nat.le_of_dvd (by omega) hqd
      exact absurd (lt_of_le_of_lt hqr hr') (not_lt.mpr (le_of_lt (hfac q hq hqm)))
    exact Or.inr ⟨hprime, hfac m hprime dvd_rfl, ⟨t, ht.symm⟩⟩

private theorem large_is_cofactor {n q : ℕ} (hn : 0 < n) (hU : n < 9216) (h2 : ¬2 ∣ n)
    (hq : q.Prime) (hqd : q ∣ n) (hbig : 97 < q) : q = divideOut n odds := by
  obtain ⟨t, ht, hfac, _⟩ := divideOut_spec odds hn hU (fun p hp => (odds_prime hp).1)
    (fun p hp => (odds_prime hp).2.1)
  have hnot : q ∉ odds := fun h => by
    have := (odds_prime h).2.2
    omega
  rcases (hq.dvd_mul).mp (by rwa [← ht] at hqd) with hqm | hqt
  · rcases cofactor_prime hn hU h2 with h1 | ⟨hp, h97, _⟩
    · rw [h1, Nat.dvd_one] at hqm
      exact absurd hqm hq.ne_one
    · exact (prime_dvd_prime_iff_eq hq hp).mp hqm
  · exact False.elim (hnot (hfac q hq hqt))

private def bump (L : ℕ) : ℕ := tally L (anchor L) (divAll L 2 14) odds

private theorem bump_sum {L : ℕ} (hL : 0 < L) (hU : L < 9216) :
    bump L = ∑ p ∈ (anchor L).primesLE.erase 2, rise L p := by
  have hpow : L < 2 ^ 14 := Nat.lt_trans hU (by decide : 9216 < 2 ^ 14)
  obtain ⟨k, _, hmul, hodd⟩ := divAll_mul (by decide) hL hpow
  set n := divAll L 2 14
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, zero_mul] at hmul
    exact hL.ne' hmul.symm
  have hlt : n < 9216 := lt_of_le_of_lt (Nat.le_of_dvd hL ⟨2 ^ k, hmul.symm⟩) hU
  have hdiv {q : ℕ} (hq : q.Prime) (h2 : 2 < q) : q ∣ L ↔ q ∣ n := by
    constructor
    · intro hqd
      rcases (hq.dvd_mul).mp (by rwa [← hmul] at hqd) with hqn | hq2
      · exact hqn
      · exact absurd ((prime_dvd_prime_iff_eq hq prime_two).mp (hq.dvd_of_dvd_pow hq2))
          (Ne.symm (_root_.ne_of_lt h2))
    · intro hqd
      rw [← hmul]
      exact hqd.mul_right _
  rw [bump, tally_eq odds hn hlt (fun p hp => (odds_prime hp).1)
    (fun p hp => (odds_prime hp).2.1) odds_nodup]
  set m := divideOut n odds with hm
  have drop_idle :
      (∑ p ∈ ((anchor L).primesLE.erase 2).filter (· ∣ L), rise L p) =
        ∑ p ∈ (anchor L).primesLE.erase 2, rise L p :=
    sum_subset (filter_subset (· ∣ L) _) fun p hp hnin =>
      rise_zero (prime_of_mem_primesLE (mem_erase.mp hp).2)
        (fun hd => hnin (mem_filter.mpr ⟨hp, hd⟩))
  rcases cofactor_prime hn hlt hodd with hm1 | ⟨hmP, hm97, hmD⟩
  · have hzero : ¬(1 < m ∧ m ≤ anchor L) := by
      rw [hm, hm1]
      exact fun h => Nat.lt_irrefl 1 h.1
    simp only [hzero, ite_false, add_zero]
    have hset : odds.toFinset.filter (fun p => p ∣ n ∧ p ≤ anchor L) =
        ((anchor L).primesLE.erase 2).filter (· ∣ L) := by
      ext q
      constructor
      · intro hq
        obtain ⟨hmem, hqd, hle⟩ := mem_filter.mp hq
        obtain ⟨hP, h2, _⟩ := odds_prime (List.mem_toFinset.mp hmem)
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm (_root_.ne_of_lt h2),
          mem_primesLE.mpr ⟨hle, hP⟩⟩, (hdiv hP h2).mpr hqd⟩
      · intro hq
        obtain ⟨herase, hqd⟩ := mem_filter.mp hq
        obtain ⟨hne, hprime⟩ := mem_erase.mp herase
        obtain ⟨hle, hP⟩ := mem_primesLE.mp hprime
        have h2 : 2 < q := lt_of_le_of_ne hP.two_le hne.symm
        have hsmall : q ≤ 97 := by
          by_contra hbig
          exact hP.ne_one ((large_is_cofactor hn hlt hodd hP ((hdiv hP h2).mp hqd) (by omega)).trans hm1)
        have hmem : q ∈ odds := by
          rw [← List.mem_toFinset, odds_set, mem_filter, mem_range]
          exact ⟨by omega, hP, h2⟩
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, (hdiv hP h2).mp hqd, hle⟩
    rw [hset, drop_idle]
  · have hbig : m ∉ odds := fun h => by
      have := (odds_prime h).2.2
      omega
    by_cases hle : m ≤ anchor L
    · have hone : 1 < m := hmP.one_lt
      have htwo : 2 < m := lt_trans (by decide : 2 < 97) hm97
      simp [hone, hle]
      have hnin : m ∉ odds.toFinset.filter (fun p => p ∣ n ∧ p ≤ anchor L) :=
        fun h => hbig (List.mem_toFinset.mp (mem_filter.mp h).1)
      rw [add_comm, ← sum_insert hnin]
      have hset : insert m (odds.toFinset.filter (fun p => p ∣ n ∧ p ≤ anchor L)) =
          ((anchor L).primesLE.erase 2).filter (· ∣ L) := by
        ext q
        constructor
        · intro hq
          rw [mem_insert] at hq
          rcases hq with rfl | hq
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm (_root_.ne_of_lt htwo),
              mem_primesLE.mpr ⟨hle, hmP⟩⟩, (hdiv hmP htwo).mpr hmD⟩
          · obtain ⟨hmem, hqd, hqle⟩ := mem_filter.mp hq
            obtain ⟨hP, h2, _⟩ := odds_prime (List.mem_toFinset.mp hmem)
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm (_root_.ne_of_lt h2),
              mem_primesLE.mpr ⟨hqle, hP⟩⟩, (hdiv hP h2).mpr hqd⟩
        · intro hq
          obtain ⟨herase, hqd⟩ := mem_filter.mp hq
          obtain ⟨hne, hprime⟩ := mem_erase.mp herase
          obtain ⟨hqle, hP⟩ := mem_primesLE.mp hprime
          have h2 : 2 < q := lt_of_le_of_ne hP.two_le hne.symm
          by_cases hqm : q = m
          · exact mem_insert.mpr (Or.inl hqm)
          · have hsmall : q ≤ 97 := by
              by_contra hgt
              exact hqm (large_is_cofactor hn hlt hodd hP ((hdiv hP h2).mp hqd) (by omega))
            have hmem : q ∈ odds := by
              rw [← List.mem_toFinset, odds_set, mem_filter, mem_range]
              exact ⟨by omega, hP, h2⟩
            exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨List.mem_toFinset.mpr hmem,
              (hdiv hP h2).mp hqd, hqle⟩))
      rw [hset, drop_idle]
    · have hzero : ¬(1 < m ∧ m ≤ anchor L) := fun h => hle h.2
      simp only [hzero, ite_false, add_zero]
      have hset : odds.toFinset.filter (fun p => p ∣ n ∧ p ≤ anchor L) =
          ((anchor L).primesLE.erase 2).filter (· ∣ L) := by
        ext q
        constructor
        · intro hq
          obtain ⟨hmem, hqd, hqle⟩ := mem_filter.mp hq
          obtain ⟨hP, h2, _⟩ := odds_prime (List.mem_toFinset.mp hmem)
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm (_root_.ne_of_lt h2),
            mem_primesLE.mpr ⟨hqle, hP⟩⟩, (hdiv hP h2).mpr hqd⟩
        · intro hq
          obtain ⟨herase, hqd⟩ := mem_filter.mp hq
          obtain ⟨hne, hprime⟩ := mem_erase.mp herase
          obtain ⟨hqle, hP⟩ := mem_primesLE.mp hprime
          have h2 : 2 < q := lt_of_le_of_ne hP.two_le hne.symm
          have hsmall : q ≤ 97 := by
            by_contra hgt
            have hq' : q = m := large_is_cofactor hn hlt hodd hP ((hdiv hP h2).mp hqd) (by omega)
            exact hle (hq' ▸ hqle)
          have hmem : q ∈ odds := by
            rw [← List.mem_toFinset, odds_set, mem_filter, mem_range]
            exact ⟨by omega, hP, h2⟩
          exact mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, (hdiv hP h2).mp hqd, hqle⟩
      rw [hset, drop_idle]

set_option allowUnsafeReducibility true in
attribute [semireducible] divAll divideOut tally

/-- Trial division by odd candidates, stopping once the square passes `n`. -/
private def oddTrial (n p : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if n < p * p then true else if n % p = 0 then false else oddTrial n (p + 2) fuel

private theorem oddTrial_iff {n p fuel : ℕ}
    (hclear : ∀ m, 2 ≤ m → m < p → m % 2 = 1 → ¬m ∣ n) (h2 : ¬2 ∣ n) (hp : 2 ≤ p)
    (hodd : p % 2 = 1) (hfuel : n < p + 2 * fuel) :
    oddTrial n p fuel = true ↔ ∀ m, 2 ≤ m → m * m ≤ n → ¬m ∣ n := by
  induction fuel generalizing p with
  | zero =>
    have hn : n < p := by simpa using hfuel
    constructor
    · intro _ m hm hs hd
      have hmp : m < p := (square_le (by omega) hs).trans_lt hn
      by_cases he : m % 2 = 0
      · exact h2 (dvd_trans (dvd_of_mod_eq_zero he) hd)
      · exact hclear m hm hmp (by omega) hd
    · intro _; rfl
  | succ fuel ih =>
    unfold oddTrial
    split_ifs with hsq hmod
    · constructor
      · intro _ m hm hs hd
        have hmp : m < p := by
          by_contra hle
          have hge : p ≤ m := le_of_not_gt hle
          exact not_le.mpr (lt_of_lt_of_le hsq (Nat.mul_le_mul hge hge)) hs
        by_cases he : m % 2 = 0
        · exact h2 (dvd_trans (dvd_of_mod_eq_zero he) hd)
        · exact hclear m hm hmp (by omega) hd
      · intro _; rfl
    · constructor
      · intro h
        cases h
      · intro h
        exact h p hp (not_lt.mp hsq) (dvd_of_mod_eq_zero hmod)
    · apply ih
      · intro m hm hlt hodd' hd
        rcases lt_or_ge m p with hmp | hmp
        · exact hclear m hm hmp hodd' hd
        · have hdis : m = p ∨ m = p + 1 := by omega
          rcases hdis with rfl | rfl
          · exact hmod ((dvd_iff_mod_eq_zero).mp hd)
          · omega
      · omega
      · omega
      · omega

private def natPrime (n : ℕ) : Bool :=
  if n < 2 then false else if n % 2 = 0 then n == 2 else oddTrial n 3 n

private theorem natPrime_iff (n : ℕ) : natPrime n = true ↔ n.Prime := by
  unfold natPrime
  by_cases hn : n < 2
  · simp only [hn, ite_true]
    constructor
    · intro h
      simp at h
    · intro hp
      exact absurd hp.two_le (not_le.mpr hn)
  · have h2 : 2 ≤ n := le_of_not_gt hn
    by_cases he : n % 2 = 0
    · simp only [hn, he, ite_false, ite_true, beq_iff_eq]
      constructor
      · rintro rfl
        exact Nat.prime_two
      · intro hp
        rcases hp.eq_two_or_odd with rfl | hodd
        · rfl
        · omega
    · simp only [hn, he, ite_false]
      have hnd : ¬2 ∣ n := by simpa [dvd_iff_mod_eq_zero] using he
      rw [oddTrial_iff (fun m hm hlt hodd hd => by omega) hnd (by decide) (by decide) (by omega)]
      rw [Nat.prime_def_le_sqrt]
      constructor
      · intro h
        exact ⟨h2, fun m hm hs hd => h m hm (Nat.le_sqrt.mp hs) hd⟩
      · intro ⟨_, h⟩ m hm hs hd
        exact h m hm (Nat.le_sqrt.mpr hs) hd

private theorem bit_prime (n : ℕ) :
    (if natPrime n then (1 : ℕ) else 0) = if n.Prime then 1 else 0 := by
  by_cases h : n.Prime
  · simp [h, (natPrime_iff n).mpr h]
  · have hb : natPrime n = false := by
      cases hb : natPrime n with
      | true => exact absurd ((natPrime_iff n).mp hb) h
      | false => rfl
    simp [h, hb]

private theorem anchor_succ (L : ℕ) :
    anchor (L + 1) = anchor L ∨ anchor (L + 1) = anchor L + 1 := by
  unfold anchor
  omega

private theorem half_counting (L : ℕ) :
    ((L + 1) / 2).primeCounting = (L / 2).primeCounting +
      if L % 2 = 1 ∧ (L / 2 + 1).Prime then 1 else 0 := by
  by_cases h : L % 2 = 1
  · have hdiv : (L + 1) / 2 = L / 2 + 1 := by omega
    simp [h, hdiv, primeCounting_succ]
  · have hdiv : (L + 1) / 2 = L / 2 := by omega
    simp [hdiv, h]

private theorem anchor_counting (L : ℕ) :
    (anchor (L + 1)).primeCounting = (anchor L).primeCounting +
      if anchor (L + 1) = anchor L + 1 ∧ (anchor (L + 1)).Prime then 1 else 0 := by
  rcases anchor_succ L with h | h
  · simp [h]
  · rw [h]
    by_cases hp : (anchor L + 1).Prime
    · simp [primeCounting_succ, hp]
    · simp [primeCounting_succ, hp]

private theorem rise_cost (L p : ℕ) : rise L p = cost (L + 1) 2 p - cost L 2 p := by
  rw [rise, clip_cost, clip_cost]

private theorem cost_mono (L p : ℕ) : cost L 2 p ≤ cost (L + 1) 2 p := by
  rw [← clip_cost, ← clip_cost]
  exact clip_mono L p

private theorem sum_sub {s : Finset ℕ} (f g : ℕ → ℕ) (hle : ∀ p ∈ s, g p ≤ f p) :
    ∑ p ∈ s, f p = ∑ p ∈ s, g p + ∑ p ∈ s, (f p - g p) := by
  have h : ∑ p ∈ s, f p = ∑ p ∈ s, (g p + (f p - g p)) := by
    refine sum_congr rfl ?_
    intro p hp
    exact (Nat.add_sub_of_le (hle p hp)).symm
  rw [h, sum_add_distrib]

private theorem total_fixed {L : ℕ} (hL : 0 < L) (hU : L < 9216) :
    total (L + 1) 2 (anchor L) = total L 2 (anchor L) + bump L := by
  rw [total, total, sum_sub (fun p => cost (L + 1) 2 p) (fun p => cost L 2 p) fun _ _ => cost_mono L _]
  have hr : ∑ p ∈ (anchor L).primesLE.erase 2, (cost (L + 1) 2 p - cost L 2 p) = bump L := by
    rw [bump_sum hL hU]
    refine sum_congr rfl ?_
    intro p _
    exact (rise_cost L p).symm
  rw [hr]

private theorem total_step {L : ℕ} (hL : 0 < L) (hU : L < 9216) :
    total (L + 1) 2 (anchor (L + 1)) = total L 2 (anchor L) + bump L +
      if anchor (L + 1) = anchor L + 1 ∧ (anchor (L + 1)).Prime then
        clip (L + 1) (anchor (L + 1)) else 0 := by
  rcases anchor_succ L with h | h
  · simp [h, total_fixed hL hU]
  · have hset := Nat.primesLE_succ (anchor L)
    by_cases hp : (anchor L + 1).Prime
    · rw [ite_eq_left hp] at hset
      have hnin : anchor L + 1 ∉ (anchor L).primesLE := fun hmem =>
        Nat.not_succ_le_self _ (Nat.le_of_mem_primesLE hmem)
      have hne : anchor L + 1 ≠ 2 := by
        have : 2 ≤ anchor L := le_max_left _ _
        omega
      have ht : total (L + 1) 2 (anchor (L + 1)) =
          cost (L + 1) 2 (anchor (L + 1)) + total (L + 1) 2 (anchor L) := by
        rw [total, h, hset, erase_insert_of_ne hne,
          sum_insert (fun hmem => hnin (mem_of_mem_erase hmem)), total]
      rw [ht, total_fixed hL hU, clip_cost, h]
      simp [hp]
      omega
    · rw [ite_eq_right hp] at hset
      have heq : total (L + 1) 2 (anchor (L + 1)) = total (L + 1) 2 (anchor L) := by
        rw [total, total, h, hset]
      rw [heq, total_fixed hL hU, h]
      simp [hp]

private structure Run where
  len : ℕ
  piL : ℕ
  piH : ℕ
  piA : ℕ
  tot : ℕ

private def origin : Run := { len := 2, piL := 1, piH := 0, piA := 1, tot := 0 }

private def agrees (r : Run) : Prop :=
  r.piL = r.len.primeCounting ∧ r.piH = (r.len / 2).primeCounting ∧
    r.piA = (anchor r.len).primeCounting ∧ r.tot = total r.len 2 (anchor r.len)

private def budget (r : Run) : ℕ :=
  48 * (2 * (r.piL - r.piA) + (r.piH - r.piA)) + r.tot

private def pass (r : Run) : Bool :=
  if r.len = 7 then true else decide (budget r ≤ 3 * lower 3 (r.len - 1))

private def step (r : Run) : Run where
  len := r.len + 1
  piL := r.piL + if natPrime (r.len + 1) then 1 else 0
  piH := r.piH + if decide (r.len % 2 = 1) && natPrime (r.len / 2 + 1) then 1 else 0
  piA := r.piA +
    if decide (anchor (r.len + 1) = anchor r.len + 1) && natPrime (anchor (r.len + 1)) then 1 else 0
  tot := r.tot + bump r.len +
    if decide (anchor (r.len + 1) = anchor r.len + 1) && natPrime (anchor (r.len + 1)) then
      clip (r.len + 1) (anchor (r.len + 1)) else 0

private theorem origin_agrees : agrees origin := by
  unfold agrees origin anchor total
  decide

private theorem guard_prime (p : Prop) [Decidable p] (n a z : ℕ) :
    (if decide p && natPrime n then a else z) = if p ∧ n.Prime then a else z := by
  by_cases hp : p <;> by_cases hq : n.Prime
  · simp [hp, hq, (natPrime_iff n).mpr hq]
  · have hb : natPrime n = false := by
      cases hb : natPrime n with
      | true => exact absurd ((natPrime_iff n).mp hb) hq
      | false => rfl
    simp [hp, hq, hb]
  · simp [hp, hq, (natPrime_iff n).mpr hq]
  · have hb : natPrime n = false := by
      cases hb : natPrime n with
      | true => exact absurd ((natPrime_iff n).mp hb) hq
      | false => rfl
    simp [hp, hq, hb]

private theorem step_agrees {r : Run} (ha : agrees r) (h2 : 2 ≤ r.len) (hU : r.len < 9216) :
    agrees (step r) := by
  rcases ha with ⟨hπ, hH, hA, hT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [step, hπ, primeCounting_succ, bit_prime]
  · simp only [step, hH, half_counting, guard_prime]
  · simp only [step, hA, anchor_counting, guard_prime]
  · simp only [step, hT, total_step (by omega) hU, guard_prime]

private def advance : ℕ → Run → Run
  | 0, r => r
  | fuel + 1, r => advance fuel (step r)

private theorem advance_add (a b : ℕ) (r : Run) :
    advance (a + b) r = advance b (advance a r) := by
  induction a generalizing r with
  | zero => simp [advance]
  | succ a ih => simp only [Nat.succ_add, advance, ih]

private theorem advance_len (fuel : ℕ) (r : Run) : (advance fuel r).len = r.len + fuel := by
  induction fuel generalizing r with
  | zero => simp [advance]
  | succ fuel ih =>
    rw [advance, ih (step r)]
    simp [step]
    omega

private theorem advance_agrees {fuel : ℕ} {r : Run} (ha : agrees r) (h2 : 2 ≤ r.len)
    (hU : r.len + fuel < 9216) : agrees (advance fuel r) := by
  induction fuel generalizing r with
  | zero => exact ha
  | succ fuel ih =>
    rw [advance]
    exact ih (step_agrees ha h2 (by omega)) (by simp [step]; omega) (by simp [step]; omega)

private def chunk : ℕ → Run → Bool × Run
  | 0, r => (true, r)
  | fuel + 1, r =>
    let next := chunk fuel (step r)
    (pass r && next.1, next.2)

private theorem bool_and {a b : Bool} (h : a && b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem chunk_sound (fuel : ℕ) (r : Run) (h : (chunk fuel r).1 = true) :
    (∀ i, i < fuel → pass (advance i r) = true) ∧ (chunk fuel r).2 = advance fuel r := by
  induction fuel generalizing r with
  | zero => exact ⟨fun i hi => absurd hi (by omega), rfl⟩
  | succ fuel ih =>
    simp only [chunk] at h ⊢
    have hpass : pass r = true := (bool_and h).1
    obtain ⟨hrest, hstate⟩ := ih (step r) (bool_and h).2
    refine ⟨?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp [advance, hpass]
      | succ i =>
        simpa [advance] using hrest i (by omega)
    · simpa [advance] using hstate

private def blocks : ℕ → Run → Bool × Run
  | 0, r => (true, r)
  | n + 1, r =>
    let next := chunk 64 r
    let rest := blocks n next.2
    (next.1 && rest.1, rest.2)

private theorem blocks_sound (n : ℕ) (r : Run) (h : (blocks n r).1 = true) :
    (∀ i, i < n * 64 → pass (advance i r) = true) ∧ (blocks n r).2 = advance (n * 64) r := by
  induction n generalizing r with
  | zero => exact ⟨fun i hi => absurd hi (by omega), by simp [blocks, advance]⟩
  | succ n ih =>
    simp only [blocks] at h ⊢
    obtain ⟨hhead, hstate⟩ := chunk_sound 64 r (bool_and h).1
    obtain ⟨htail, hrest⟩ := ih (chunk 64 r).2 (bool_and h).2
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases hlow : i < 64
      · exact hhead i hlow
      · have hj : i - 64 < n * 64 := by omega
        have hsum : i = 64 + (i - 64) := by omega
        rw [hsum, advance_add, ← hstate]
        exact htail (i - 64) hj
    · rw [hrest, hstate]
      have hmul : (n + 1) * 64 = 64 + n * 64 := by omega
      rw [hmul, advance_add]

set_option maxHeartbeats 0
set_option maxRecDepth 2048

/-- Lengths `2` through `9215`: `143` blocks of `64`, then the last `62` steps. -/
private theorem scanned :
    (blocks 143 origin).1 = true ∧ (chunk 62 (blocks 143 origin).2).1 = true := by
  decide +kernel

private theorem scanned_pass (i : ℕ) (hi : i < 9214) : pass (advance i origin) = true := by
  obtain ⟨hblocks, htail0⟩ := scanned
  obtain ⟨hlow, hstate⟩ := blocks_sound 143 origin hblocks
  obtain ⟨htail, _⟩ := chunk_sound 62 (blocks 143 origin).2 htail0
  by_cases hsplit : i < 143 * 64
  · exact hlow i hsplit
  · have hj : i - 143 * 64 < 62 := by omega
    have hsum : i = 143 * 64 + (i - 143 * 64) := by omega
    rw [hsum, advance_add, ← hstate]
    exact htail (i - 143 * 64) hj

private theorem budget_price {r : Run} (ha : agrees r) :
    budget r = price r.len 2 (anchor r.len) := by
  rcases ha with ⟨hπ, hH, hA, hT⟩
  simp only [budget, price, rough, hπ, hH, hA, hT]
  norm_num

private theorem pass_price {r : Run} (h : pass r = true) (h7 : r.len ≠ 7) (ha : agrees r) :
    price r.len 2 (anchor r.len) ≤ 3 * lower 3 (r.len - 1) := by
  unfold pass at h
  simp only [h7, ite_false] at h
  have hineq := of_decide_eq_true h
  rwa [budget_price ha] at hineq

private theorem anchor_price {L : ℕ} (h2 : 2 ≤ L) (hU : L < 9216) (h7 : L ≠ 7) :
    price L 2 (anchor L) ≤ 3 * lower 3 (L - 1) := by
  have hpass := scanned_pass (L - 2) (by omega)
  have hbound : origin.len + (L - 2) < 9216 := by
    simp only [origin]
    omega
  have hag := advance_agrees origin_agrees (by decide : (2 : ℕ) ≤ 2) hbound
  have hlen : (advance (L - 2) origin).len = L := by
    rw [advance_len]
    simp [origin]
    omega
  simpa [hlen] using pass_price hpass (by simpa [hlen] using h7) hag

private theorem seven {S : Finset ℕ} {y x : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y) (hp : y.Prime)
    (hy : y ≤ 7) (h₃ : 7 < 3 * y) :
    (∑ t ∈ (window 0 7).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x 7 := by
  have hy3 : 3 ≤ y := by omega
  have hy7 : y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by omega
  rcases hy7 with rfl | rfl | rfl | rfl | rfl
  · exact window_of_price (k := 1) hS hp h₃ (by decide)
  · exact absurd hp (by decide : ¬Nat.Prime 4)
  · exact window_of_price (k := 1) hS hp h₃ (by decide)
  · exact absurd hp (by decide : ¬Nat.Prime 6)
  · exact window_of_price (k := 1) hS hp h₃ (by decide)

theorem window {S : Finset ℕ} {y x L : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y) (hp : y.Prime)
    (hy : y ≤ L) (h₃ : L < 3 * y) (hl : L < 9216) :
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  have h2 : 2 ≤ L := hp.two_le.trans hy
  by_cases h7 : L = 7
  · subst h7
    exact seven hS hp hy h₃
  · exact window_of_price (k := 2) hS hp h₃
      ((price_antitone (le_max_left _ _) (by
        have hfloor : L / 3 ≤ anchor L := le_max_right _ _
        omega) (anchor_le hp.two_le h₃) hy).trans (anchor_price h2 hl h7))

end ErdosSuranyi708.GeometricSieve.Short
