module

public import conjectures.ErdosSuranyi708.Pointwise.Factorial
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset Real

noncomputable def primeLogMoment (n : ℕ) : ℝ :=
  ∑ p ∈ n.primesLE, log p / ((p:ℝ)-1)

theorem factorial_digit_error {p n : ℕ} (hp : p.Prime) (hn : 0<n) :
    (n:ℝ) / (p-1) * log p ≤ n.factorial.factorization p * log p + log p + log n := by
  have hdigs : ∀ l : List ℕ, (∀ z∈l, z<p) → l.sum ≤ (p-1) * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
      intro h
      have hz := h z (by simp)
      have hh := ih (fun t ht ↦ h t (List.mem_cons_of_mem _ ht))
      simp only [List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have hd := hdigs (p.digits n) (fun z hz ↦ Nat.digits_lt_base hp.one_lt hz)
  rw [Nat.length_digits p n hp.one_lt hn.ne'] at hd
  have hf := Nat.sub_one_mul_factorization_factorial (n:=n) hp
  have he : n ≤ (p-1)*n.factorial.factorization p + (p-1)*(Nat.log p n + 1) := by omega
  have hp' : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have he' : (n:ℝ) ≤ ((p:ℝ)-1)*n.factorial.factorization p + ((p:ℝ)-1)*((Nat.log p n:ℝ)+1) := by
    have hr : (n:ℝ) ≤ ((p-1:ℕ):ℝ)*n.factorial.factorization p +
        ((p-1:ℕ):ℝ)*((Nat.log p n:ℝ)+1) := by exact_mod_cast he
    simpa [Nat.cast_sub hp.one_lt.le] using hr
  have he'' : (n:ℝ)/((p:ℝ)-1) ≤ n.factorial.factorization p + ((Nat.log p n:ℝ)+1) := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [he']
  have hpow : (p:ℝ)^(Nat.log p n) ≤ n := by exact_mod_cast Nat.pow_log_le_self p hn.ne'
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow] at hlog
  have hl := mul_le_mul_of_nonneg_right he'' (log_natCast_nonneg p)
  linarith only [hl,hlog]

private lemma large_error {p n : ℕ} (hp : p.Prime) (hpn : p≤n) :
    (n:ℝ)/(p-1)*log p ≤ n.factorial.factorization p*log p + log p +
      ((n:ℝ)*log n) * (1/((p:ℝ)*((p:ℝ)-1))) := by
  have hp' : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp₀ : (0:ℝ)<p := by linarith
  have hp₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₁ : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n+2 by omega)]
    have h := single_le_sum (s:=Ico 1 (Nat.log p n+2)) (f:=fun i ↦ n/p^i)
      (fun i _ ↦ Nat.zero_le _) (show 1∈Ico 1 (Nat.log p n+2) from mem_Ico.mpr ⟨by decide,by omega⟩)
    simpa using h
  have h₂ : (n:ℝ)/(p:ℝ) ≤ ((n/p:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ hp₀).mpr
    exact_mod_cast (show n≤(n/p+1)*p by have := Nat.lt_mul_div_succ n hp.pos; simpa [Nat.mul_comm] using this.le)
  have h₁' : ((n/p:ℕ):ℝ) ≤ n.factorial.factorization p := by exact_mod_cast h₁
  have hbase : (n:ℝ)/((p:ℝ)-1) = (n:ℝ)/p + (n:ℝ)/((p:ℝ)*(p-1)) := by field_simp; ring
  have hl : log (p:ℝ) ≤ log n := log_le_log hp₀ (by exact_mod_cast hpn)
  have he := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ) / ((p:ℝ)*(p-1)))
  have hb := mul_le_mul_of_nonneg_right (h₂.trans (by linarith only [h₁'] : ((n/p:ℕ):ℝ)+1≤n.factorial.factorization p+1)) (log_natCast_nonneg p)
  rw [hbase]
  simp only [div_eq_mul_inv,one_mul] at he hb ⊢
  linarith only [he,hb]

theorem factorial_log_sum (n : ℕ) :
    ∑ p∈n.primesLE, (n.factorial.factorization p : ℝ)*log p = log (n.factorial:ℝ) := by
  have hh : n.primesLE = n.factorial.primeFactors := by
    ext p
    simp only [Nat.mem_primesLE,Nat.mem_primeFactors]
    refine ⟨fun ⟨hl,hp⟩ ↦ ⟨hp,hp.dvd_factorial.mpr hl,Nat.factorial_ne_zero _⟩, ?_⟩
    exact fun ⟨hp,hd,_⟩ ↦ ⟨hp.dvd_factorial.mp hd,hp⟩
  rw [hh,log_nat_eq_sum_factorization]
  rfl

private lemma reciprocal_tail {k n : ℕ} (hk : 0<k) (hkn : k≤n) :
    (∑ j∈Ioc k n, 1/((j:ℝ)*(j-1))) = (1:ℝ)/k-1/n := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one (by omega),sum_insert (by simp),ih]
    push_cast
    have hn : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    have hn' : (n:ℝ)+1≠0 := by positivity
    have hk' : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
    rw [add_sub_cancel_right]
    field_simp [hn,hn',hk']
    ring

private lemma prime_errors {k n : ℕ} (hk : 0<k) (hkn : k≤n) :
    (n:ℝ)*primeLogMoment n ≤ log (n.factorial:ℝ) + Chebyshev.theta n +
      k*log n + (n:ℝ)*log n/k := by
  let P := n.primesLE
  let c := fun p : ℕ ↦ (1:ℝ)/((p:ℝ)*(p-1))
  let A := P.filter (·≤k)
  let D := P.filter (k<·)
  have hA : A ⊆ Ioc 0 k := fun p hp ↦ mem_Ioc.mpr
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos,(mem_filter.mp hp).2⟩
  have hD : D ⊆ Ioc k n := fun p hp ↦ mem_Ioc.mpr
    ⟨(mem_filter.mp hp).2,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩
  have ha : (A.card:ℝ) ≤ k := by exact_mod_cast (by simpa using card_le_card hA : A.card≤k)
  have hd := sum_le_sum_of_subset_of_nonneg (f:=c) hD (fun p hp _ ↦ by
    have h : 1<(p:ℝ) := by exact_mod_cast (show 1<p from lt_of_le_of_lt hk (mem_Ioc.mp hp).1)
    dsimp [c]
    positivity)
  have he : (∑ p∈D, c p) ≤ (1:ℝ)/k := by
    have hh : (∑ p∈Ioc k n, c p) = (1:ℝ)/k-1/n := reciprocal_tail hk hkn
    linarith [show (0:ℝ)≤1/n by positivity]
  have hw : (∑ p∈P, if p≤k then log n else ((n:ℝ)*log n)*c p) ≤
      (k:ℝ)*log n + (n:ℝ)*log n/k := by
    have heq : (∑ p∈P, if p≤k then log n else ((n:ℝ)*log n)*c p) =
        (∑ _p∈A, log n)+(∑ p∈D, ((n:ℝ)*log n)*c p) := by
      dsimp only [A,D]
      rw [sum_filter,sum_filter,←sum_add_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p≤k <;> simp [hp,show (k<p) ↔ ¬p≤k by omega]
    rw [heq,sum_const,nsmul_eq_mul,←mul_sum]
    have hneg : 0 ≤ (n:ℝ)*log n := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_right ha (log_natCast_nonneg n)
    have h₂ := mul_le_mul_of_nonneg_left he hneg
    simp only [div_eq_mul_inv,one_mul] at h₂ ⊢
    linarith only [h₁,h₂]
  have hpt (p : ℕ) (hp : p∈P) : (n:ℝ)*(log p/(p-1)) ≤
      ((n.factorial.factorization p:ℝ)*log p + log p) +
      (if p≤k then log n else ((n:ℝ)*log n)*c p) := by
    obtain ⟨hpn,hp'⟩ := Nat.mem_primesLE.mp hp
    by_cases hh : p≤k
    · simp only [hh,ite_true]
      have hx := factorial_digit_error hp' (hk.trans_le hkn)
      simp only [div_eq_mul_inv,mul_assoc,mul_comm] at hx ⊢
      exact hx
    · simp only [hh,ite_false,c]
      have hx := large_error hp' hpn
      simp only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] at hx ⊢
      exact hx
  have hsum := sum_le_sum hpt
  rw [←mul_sum, sum_add_distrib, sum_add_distrib] at hsum
  have hf : (∑ p∈P, (n.factorial.factorization p:ℝ)*log p) = log (n.factorial:ℝ) := factorial_log_sum n
  have ht : (∑ p∈P, log (p:ℝ)) = Chebyshev.theta n := (Chebyshev.theta_eq_sum_primesLE_log n).symm
  rw [hf,ht] at hsum
  change (n:ℝ)*primeLogMoment n ≤ _ at hsum
  linarith

private lemma sqrt_log_bound {n : ℕ} (hn : 65536≤n) : log (n:ℝ) ≤ (n.sqrt:ℝ)/20 := by
  let k := n.sqrt
  have hk : 256 ≤ k := Nat.le_sqrt.mpr (by simpa [k] using hn)
  have hk' : (256:ℝ) ≤ k := by exact_mod_cast hk
  have hsq : (n:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hl := log_le_log hn₀ hsq
  rw [log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hh := log_le_sub_one_of_pos (by positivity : 0<((k:ℝ)+1)/256)
  rw [log_div (by positivity) (by norm_num), show log (256:ℝ)=8*log 2 by
    rw [show (256:ℝ)=2^8 by norm_num,log_pow]; norm_num] at hh
  change log (n:ℝ) ≤ (k:ℝ)/20
  linarith only [hk',hl,hh,Real.log_two_lt_d9]

/-- An explicit logarithmic prime moment above the elementary cutoff. -/
theorem primeLogMoment_le {n : ℕ} (hn : 65536≤n) :
    primeLogMoment n ≤ log (n:ℝ) + 1/2 := by
  let k := n.sqrt
  have hk : 256 ≤ k := Nat.le_sqrt.mpr (by simpa [k] using hn)
  have hk' : (256:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (65536:ℝ) ≤ n := by exact_mod_cast hn
  have hk₀ : (0:ℝ)<k := by linarith
  have hn₀ : (0:ℝ)<n := by linarith
  have hsq : (k:ℝ)*(k:ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hkL : (k:ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le_self n
  have he := prime_errors (k:=k) (n:=n) (by omega) (Nat.sqrt_le_self n)
  have hlog : log (n:ℝ) ≤ (k:ℝ)/20 := sqrt_log_bound hn
  have hl := mul_le_mul_of_nonneg_left hlog hk₀.le
  have hl' := mul_le_mul_of_nonneg_left hlog hn₀.le
  have hnlog : (n:ℝ)*log n/k ≤ (n:ℝ)/20 := (div_le_iff₀ hk₀).mpr (by linarith only [hl'])
  have hfac := (log_factorial_bounds n (by omega)).2
  have htheta := Chebyshev.theta_le_log4_mul_x hn₀.le
  have hconst : log (4:ℝ) ≤ 139/100 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    linarith [Real.log_two_lt_d9]
  have hsmall : 1+log (n:ℝ) ≤ (n:ℝ)/100 := by
    have hh := mul_le_mul_of_nonneg_left hk' hk₀.le
    nlinarith only [hsq,hh,hlog,hk']
  apply le_of_mul_le_mul_left (a:=(n:ℝ)) _ hn₀
  linarith only [he,hfac,htheta,mul_le_mul_of_nonneg_right hconst hn₀.le,
    hl,hsq,hnlog,hsmall]

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Finset Real

private def scale := 100000000
private def modulus := 4014476939333036189094441199026045136645885247730
private theorem modulus_eq : modulus = primorial 127 := by decide +kernel
private def numerator (n : ℕ) := 1024 - (n^64).log2
private def term (n : ℕ) := numerator n * scale / (1024 * (n-1)) + 1
private def upper (n : ℕ) : ℕ :=
  if n ≤ 127 then (if n.Prime then term n else 0)
  else if n.Coprime modulus then term n else 0

private def block (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => f b
  | k+1 => block f b k + block f (b+2^k) k

private theorem block_sum (f : ℕ → ℕ) (b k : ℕ) :
    block f b k = ∑ j ∈ range (2^k), f (b+j) := by
  induction k generalizing b with
  | zero => simp [block]
  | succ k ih => simp [block, pow_succ, Nat.mul_two, sum_range_add, ih, Nat.add_assoc]

private def roughSet (w n : ℕ) := (Ioc 0 n).filter (Nat.Coprime · w)

private theorem roughSet_mono (w : ℕ) : Monotone (roughSet w) :=
  fun _ _ h ↦ filter_subset_filter _ (Ioc_subset_Ioc_right h)

private lemma roughSet_step {p w : ℕ} (hp : p.Prime) (hw : p.Coprime w) (n : ℕ) :
    (roughSet (p*w) n).card = (roughSet w n).card - (roughSet w (n/p)).card := by
  let D := (roughSet w n).filter (p ∣ ·)
  have hd : D = (roughSet w (n/p)).image (p*·) := by
    ext t
    constructor
    · intro ht
      obtain ⟨hs,j,rfl⟩ := mem_filter.mp ht
      obtain ⟨hi,hj⟩ := mem_filter.mp hs
      have h := mem_Ioc.mp hi
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,
        (Nat.coprime_mul_iff_left.mp hj).2⟩,rfl⟩
      · by_contra! e; simp [Nat.eq_zero_of_le_zero e] at h
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using h.2)
    · intro ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      obtain ⟨hj,hn⟩ := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hj,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hn⟩,
        Nat.coprime_mul_iff_left.mpr ⟨hw,hc⟩⟩,dvd_mul_right ..⟩
  have he : roughSet (p*w) n = roughSet w n \ D := by
    ext t
    simp only [roughSet,D,mem_filter,mem_sdiff,Nat.coprime_mul_iff_right,
      show t.Coprime p ↔ ¬p∣t from Nat.coprime_comm.trans hp.coprime_iff_not_dvd]
    tauto
  rw [he,card_sdiff_of_subset (show D ⊆ roughSet w n from filter_subset ..)]
  rw [hd,card_image_of_injective]
  exact fun _ _ h ↦ Nat.mul_left_cancel hp.pos h

/-- Count the integers at most n that survive the listed prime divisors. -/
def sift : List ℕ → ℕ → ℕ
  | [], n => n
  | p::ps,n => if n<p then sift ps n else sift ps n - sift ps (n/p)

private theorem sift_zero (ps : List ℕ) : sift ps 0 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sift,ih]

theorem sift_cons (p n : ℕ) (ps : List ℕ) : sift (p::ps) n = sift ps n-sift ps (n/p) := by
  by_cases h : n<p
  · simp [sift,h,Nat.div_eq_of_lt h,sift_zero]
  · simp [sift,h]

def admissible : List ℕ → Bool
  | [] => true
  | p::ps => decide p.Prime && decide (p.Coprime ps.prod) && admissible ps

private lemma sift_eq (ps : List ℕ) (h : admissible ps) (n : ℕ) :
    sift ps n = (roughSet ps.prod n).card := by
  induction ps generalizing n with
  | nil => simp [sift,roughSet]
  | cons p ps ih =>
    obtain ⟨⟨hp,hc⟩,ht⟩ := (by simpa only [admissible,Bool.and_eq_true,decide_eq_true_eq] using h :
      (p.Prime ∧ p.Coprime ps.prod) ∧ admissible ps)
    simp only [sift_cons,List.prod_cons,roughSet_step hp hc,ih ht]

theorem sift_mono {ps : List ℕ} (h : admissible ps) : Monotone (sift ps) := by
  intro a b hab
  rw [sift_eq _ h,sift_eq _ h]
  exact card_le_card (roughSet_mono _ hab)

/-- Every prime above the sieve divisors survives in the interval count. -/
theorem prime_diff_le_sift {ps : List ℕ} (h : admissible ps) {a b : ℕ}
    (hsmall : ∀ q∈ps, 0<q ∧ q≤a) (hab : a≤b) :
    b.primeCounting-a.primeCounting ≤ sift ps b-sift ps a := by
  rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting,
    ←card_sdiff_of_subset (Nat.primesLE_mono hab),sift_eq _ h,sift_eq _ h,
    ←card_sdiff_of_subset (roughSet_mono _ hab)]
  apply card_le_card
  intro p hp
  obtain ⟨hq,hn⟩ := mem_sdiff.mp hp
  obtain ⟨hl,pp⟩ := Nat.mem_primesLE.mp hq
  have hg : a<p := by by_contra! e; exact hn (Nat.mem_primesLE.mpr ⟨e,pp⟩)
  have hc : p.Coprime ps.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq ↦
    pp.coprime_iff_not_dvd.mpr (fun hd ↦ (hg.not_ge ((Nat.le_of_dvd (hsmall q hq).1 hd).trans (hsmall q hq).2)))
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,hl⟩,hc⟩,
    fun ht ↦ hg.not_ge (mem_Ioc.mp (mem_filter.mp ht).1).2⟩

private def trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

private lemma sift_interval {a b : ℕ} (ha : 31≤a) (hb : a≤b) :
    (b.primesLE \ a.primesLE).card ≤ sift trialPrimes b - sift trialPrimes a := by
  rw [card_sdiff_of_subset (Nat.primesLE_mono hb),Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]
  apply prime_diff_le_sift (by decide +kernel : admissible trialPrimes = true) _ hb
  have ht : ∀ q∈trialPrimes, 0<q ∧ q≤31 := by decide
  exact fun q hq ↦ ⟨(ht q hq).1,(ht q hq).2.trans ha⟩

private lemma term_antitone {u v : ℕ} (hu : 2≤u) (hv : u≤v) : term v ≤ term u := by
  have hp : u^64 ≤ v^64 := Nat.pow_le_pow_left hv _
  have hlog : (u^64).log2 ≤ (v^64).log2 := by
    have h₁ : 2^((u^64).log2) ≤ u^64 := (Nat.le_log2 (pow_ne_zero 64 (by omega : u≠0))).mp le_rfl
    exact (Nat.le_log2 (pow_ne_zero 64 (by omega : v≠0))).mpr (h₁.trans hp)
  unfold term numerator
  exact Nat.add_le_add_right (Nat.div_le_div (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hlog _))
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hv _)) (by omega)) _

private lemma block_charge (a : ℕ) (ha : 31≤a) :
    ∑ p∈(a+1024).primesLE \ a.primesLE, term p ≤
      (sift trialPrimes (a+1024)-sift trialPrimes a)*term (a+1) := by
  have h := sum_le_sum (s:=(a+1024).primesLE \ a.primesLE) (g:=fun _ ↦ term (a+1)) fun p hp ↦ by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hp
    have hgt : a<p := by by_contra! h; exact hn (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primesLE hl⟩)
    exact term_antitone (by omega) hgt
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (sift_interval ha (Nat.le_add_right ..)))

private def tailBudget (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => let b := a+1024*k
           tailBudget a k + (sift trialPrimes (b+1024)-sift trialPrimes b)*term (b+1)

private theorem tail_correct (a k : ℕ) (ha : 31≤a) :
    ∑p∈(a+1024*k).primesLE, term p ≤ (∑p∈a.primesLE,term p)+tailBudget a k := by
  induction k with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,tailBudget,le_refl]
  | succ k ih =>
    let b := a+1024*k
    have h := sum_sdiff (Nat.primesLE_mono (Nat.le_add_right b 1024)) (f:=term)
    have hh := block_charge b (ha.trans (Nat.le_add_right ..))
    have he : a+1024*(k+1) = b+1024 := by dsimp [b]; omega
    rw [he]
    calc
      _ = _ := h.symm
      _ ≤ _ := Nat.add_le_add hh ih
      _ = _ := (Nat.add_comm _ (_ + _)).trans (Nat.add_assoc _ _ _)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem certificate : block upper 1 13 + tailBudget 8192 56 ≤ 250600000 := by decide +kernel

private theorem base_log : log (65536:ℝ) = 16*log 2 := by
  rw [show (65536:ℝ) = 2^16 by norm_num, Real.log_pow]
  norm_num

private theorem upper_prime (p : ℕ) (hp : p.Prime) : upper p = term p := by
  by_cases h : p ≤ 127
  · simp [upper,h,hp]
  · have hc : p.Coprime modulus := hp.coprime_iff_not_dvd.mpr (by rwa [modulus_eq, hp.dvd_primorial_iff])
    simp [upper,h,hc]

private theorem base_term (p : ℕ) (hp : p.Prime) (hle : p ≤ 65536) :
    (1-log (p:ℝ)/log (65536:ℝ))/((p:ℝ)-1) ≤ (term p:ℝ)/scale := by
  rw [base_log]
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hpm : (0:ℝ) < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hp1 : 0 < p-1 := by have := hp.one_lt; omega
  have hl₂ : 0 < log (2:ℝ) := log_pos (by norm_num)
  let j := (p^64).log2
  have hlow : (2:ℕ)^j ≤ p^64 := (Nat.le_log2 (pow_ne_zero 64 hp.ne_zero)).mp le_rfl
  have hpow : (2:ℝ)^j ≤ (p:ℝ)^64 := by exact_mod_cast hlow
  have hj := log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hj
  norm_num1 at hj
  have hpmax := log_le_log hp0 (by exact_mod_cast hle : (p:ℝ) ≤ 65536)
  rw [base_log] at hpmax
  have hjle : j ≤ 1024 := by
    exact_mod_cast (show (j:ℝ) ≤ 1024 from (le_of_mul_le_mul_right (a := log (2:ℝ))
      (by linarith only [hj,hpmax]) hl₂))
  have hn : (numerator p : ℝ) = 1024-j := by
    change ((1024-j:ℕ):ℝ) = _
    rw [Nat.cast_sub hjle]
    norm_num
  have hr : numerator p*scale ≤ term p*(1024*(p-1)) := by
    have hh := Nat.lt_mul_div_succ (numerator p*scale) (show 0 < 1024*(p-1) by positivity)
    unfold term
    simpa [Nat.mul_comm] using hh.le
  have hr' : (numerator p : ℝ)*scale ≤ (term p:ℝ)*(1024*((p:ℝ)-1)) := by
    have hc : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub hp.one_le]; norm_num
    simpa only [Nat.cast_mul, hc, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hr : ((numerator p*scale : ℕ):ℝ) ≤ ((term p*(1024*(p-1)):ℕ):ℝ))
  have hratio : (1-log (p:ℝ)/(16*log 2))*1024 ≤ numerator p := by
    rw [hn]
    field_simp [hl₂.ne']
    linarith only [hj]
  have hscale : (0:ℝ) < scale := by norm_num [scale]
  rw [div_le_div_iff₀ hpm hscale]
  nlinarith only [hr', mul_le_mul_of_nonneg_right hratio hscale.le]

/-- An explicit upper bound for the first value in partial summation. -/
theorem reciprocal_base :
    (∑ p ∈ Nat.primesLE 65536, (1-log (p:ℝ)/log (65536:ℝ))/((p:ℝ)-1)) ≤ 2506/1000 := by
  have hs := sum_le_sum (s := Nat.primesLE 65536) (fun p hp ↦
    base_term p (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp))
  rw [← sum_div] at hs
  have hsub : Nat.primesLE 8192 ⊆ Ico 1 8193 := by
    intro p hp
    exact mem_Ico.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp)⟩
  have hsmall : (∑p∈(8192:ℕ).primesLE,term p) ≤ block upper 1 13 := by
    rw [sum_congr rfl (fun p hp ↦ (upper_prime p (Nat.prime_of_mem_primesLE hp)).symm)]
    apply (sum_le_sum_of_subset (f:=upper) hsub).trans_eq
    simp [block_sum, sum_Ico_eq_sum_range, Nat.add_comm]
  have hnum : (∑p∈(65536:ℕ).primesLE,term p) ≤ 250600000 :=
    (tail_correct 8192 56 (by decide)).trans ((Nat.add_le_add_right hsmall _).trans certificate)
  have hreal : (∑ p ∈ Nat.primesLE 65536, (term p:ℝ)) ≤ 250600000 := by exact_mod_cast hnum
  exact hs.trans (by norm_num [scale]; linarith only [hreal])

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Finset Real

private noncomputable def H (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, 1/((p:ℝ)-1)

private theorem potential_mono {u v m : ℝ} (hu : 0 < u) (huv : u ≤ v) (hm : m ≤ u+1/2) :
    log u+(m-1/2)/u ≤ log v+(m-1/2)/v := by
  have hv := hu.trans_le huv
  have hlog := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at hlog
  have hpos : 0 ≤ 1/u-1/v := sub_nonneg.mpr (one_div_le_one_div_of_le hu huv)
  have hmul := mul_le_mul_of_nonneg_right (show m-1/2 ≤ u by linarith) hpos
  have he : u*(1/u-1/v) = 1-u/v := by field_simp
  rw [he] at hmul
  linarith only [hlog, show (m-1/2)/u-(m-1/2)/v ≤ 1-u/v by
    convert hmul using 1; ring]

private theorem initial_log : 11 ≤ log (65536:ℝ) ∧ 2402/1000 ≤ log (log (65536:ℝ)) := by
  have hb : log (65536:ℝ) = 16*log 2 := by
    rw [show (65536:ℝ) = 2^16 by norm_num, Real.log_pow]
    norm_num
  have hnu : (277:ℝ)/25 ≤ log 65536 := by rw [hb]; linarith [Real.log_two_gt_d9]
  have hp : (2:ℝ)^52 ≤ (277/25)^15 := by norm_num
  have hl := Real.log_le_log (by positivity) hp
  rw [log_pow, log_pow] at hl
  norm_num1 at hl
  have hv := Real.log_le_log (by norm_num) hnu
  constructor <;> linarith [Real.log_two_gt_d9]

private theorem base_potential : H 65536 ≤ log (log (65536:ℝ))+
    (primeLogMoment 65536-1/2)/log 65536+0.15 := by
  have he : H 65536 - primeLogMoment 65536/log 65536 =
      ∑ p ∈ Nat.primesLE 65536, (1-log (p:ℝ)/log (65536:ℝ))/((p:ℝ)-1) := by
    rw [H, primeLogMoment, sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hr := reciprocal_base
  rw [← he] at hr
  have hlog := initial_log
  have hh : (1/2:ℝ)/log 65536 ≤ 1/22 := (div_le_iff₀ (by linarith : 0 < log (65536:ℝ))).2
    (by linarith)
  rw [sub_div]
  linarith

private theorem potential {n : ℕ} (hn : 65536 ≤ n) :
    H n ≤ log (log (n:ℝ)) + (primeLogMoment n-1/2)/log n + 0.15 := by
  induction n, hn using Nat.le_induction with
  | base => exact base_potential
  | succ n hn ih =>
    have hn0 : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have hl := log_pos hn0
    have hlt : log (n:ℝ) ≤ log ((n+1:ℕ):ℝ) := Real.log_le_log (by linarith) (by simp)
    have hm := potential_mono hl hlt (primeLogMoment_le hn)
    have hh : H n ≤ log (log ((n+1:ℕ):ℝ)) + (primeLogMoment n-1/2)/log ((n+1:ℕ):ℝ) + 0.15 :=
      by linarith only [ih, hm]
    have hv : log ((n+1:ℕ):ℝ) ≠ 0 := (hl.trans_le hlt).ne'
    by_cases hp : (n+1).Prime
    · have hH : H (n+1) = 1/(((n+1:ℕ):ℝ)-1) + H n := by
        simp [H, Nat.primesLE_succ, hp, Nat.notMem_primesLE]
      have hA : primeLogMoment (n+1) = log ((n+1:ℕ):ℝ)/(((n+1:ℕ):ℝ)-1) + primeLogMoment n := by
        simp [primeLogMoment, Nat.primesLE_succ, hp, Nat.notMem_primesLE]
      rw [hH, hA, add_sub_assoc, add_div, div_right_comm (log ((n+1:ℕ):ℝ)), div_self hv]
      linarith only [hh]
    · simpa only [H, primeLogMoment, Nat.primesLE_succ, ite_eq_right hp] using hh

/-- The reciprocal sum needed when the cutoff exceeds one third of the length. -/
theorem prime_recip_sum_le {n : ℕ} (hn : 3000000 ≤ n) :
    (∑ p ∈ Nat.primesLE n, 1/((p:ℝ)-1)) ≤ log (log (n:ℝ))+1.15 := by
  have hb : 65536 ≤ n := by omega
  have hpot := potential hb
  have hA := primeLogMoment_le hb
  have hlog : 0 < log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hdiv : (primeLogMoment n-1/2)/log n ≤ 1 := (div_le_iff₀ hlog).2 (by linarith)
  change H n ≤ _
  linarith

end ErdosSuranyi708.GeometricSieve
