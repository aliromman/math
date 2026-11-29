module

public import conjectures.ErdosSuranyi708.Pointwise.SieveCore
public import Mathlib.Tactic.IntervalCases
public import conjectures.ErdosSuranyi708.Pointwise.SieveBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-! Moving a weighted count from the initial segment to every interval of the same length. -/

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset

private def small : Finset ℕ := {2,3,5,7}
private def expo (T : Finset ℕ) (n : ℕ) := ∑ p ∈ T, (n.gcd 420).factorization p
private def scaled (T : Finset ℕ) (n : ℕ) := 2^(5-expo T n)
private def total (T : Finset ℕ) (a k : ℕ) := ∑ j ∈ range k, scaled T (a+j+1)

private lemma small_eq : (420:ℕ).primeFactors = small := by decide +kernel

private lemma exponent_small (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, (n.gcd 420).factorization p) = expo (S ∩ small) n := by
  symm
  apply sum_subset inter_subset_left
  intro p hp hn
  have hout : p ∉ small := fun h ↦ hn (mem_inter.mpr ⟨hp,h⟩)
  apply not_ne_iff.mp
  intro h
  have hm : p ∈ (n.gcd 420).primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact h
  apply hout
  rw [←small_eq]
  exact Nat.primeFactors_mono (Nat.gcd_dvd_right n 420) (by decide) hm

private lemma exponent_bound (S : Finset ℕ) (n : ℕ) : expo (S ∩ small) n ≤ 5 := by
  have hpos : 0 < n.gcd 420 := Nat.gcd_pos_of_pos_right _ (by decide)
  calc
    _ ≤ ∑ p ∈ S ∩ small, (420:ℕ).factorization p :=
      sum_le_sum fun p _ ↦ (Nat.factorization_le_iff_dvd hpos.ne' (by decide)).mpr
        (Nat.gcd_dvd_right n 420) p
    _ ≤ ∑ p ∈ small, (420:ℕ).factorization p := sum_le_sum_of_subset inter_subset_right
    _ = 5 := by decide +kernel

private lemma cast_scaled (S : Finset ℕ) (n : ℕ) :
    (scaled (S ∩ small) n : ℝ) = 32 * weight S (n.gcd 420) := by
  have he := exponent_bound S n
  rw [weight,exponent_small]
  unfold scaled
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have hplus : (5-expo (S ∩ small) n) + expo (S ∩ small) n = 5 := by omega
  have hh := congrArg (fun e : ℕ ↦ (2:ℝ)^e) hplus
  rw [pow_add] at hh
  rw [one_div,inv_pow,←div_eq_mul_inv]
  apply (eq_div_iff (by positivity)).mpr
  norm_num at hh
  exact hh

private lemma upper_scaled (S : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    32 * weight S n ≤ (scaled (S ∩ small) n : ℝ) := by
  rw [cast_scaled]
  have hg : 0 < n.gcd 420 := Nat.gcd_pos_of_pos_right _ (by decide)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (sum_le_sum fun p (_ : p ∈ S) ↦
    (Nat.factorization_le_iff_dvd hg.ne' hn.ne').mpr (Nat.gcd_dvd_left n 420) p)

private lemma small_exact (S : Finset ℕ) {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 7) :
    (scaled (S ∩ small) n : ℝ) = 32*weight S n := by
  have hd : n ∣ 420 := by interval_cases n <;> decide
  rw [cast_scaled,Nat.gcd_eq_left hd]

private lemma periodic_scaled (T : Finset ℕ) (a j : ℕ) :
    scaled T (a%420+j+1) = scaled T (a+j+1) := by
  have e : Nat.ModEq 420 (a%420+j+1) (a+j+1) :=
    ((Nat.mod_modEq a 420).add_right j).add_right 1
  unfold scaled expo
  rw [e.gcd_eq]

private lemma window_sum (f : ℕ→ℝ) (a k : ℕ) :
    (∑ j ∈ range k, f (a+j+1)) = mass f a k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,mass_add_one]

private theorem short_table :
    ∀ a ∈ range 420, ∀ T ∈ small.powerset, ∀ k ∈ Icc 3 7,
      total T a (k+1) + 32 ≤ 2*total T 0 k := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem short_mass (S : Finset ℕ) (a K : ℕ) (hlo : 3 ≤ K) (hhi : K ≤ 7) :
    mass (weight S) a (K+1)+1 ≤ 2*mass (weight S) 0 K := by
  let T := S ∩ small
  have he := short_table (a%420) (mem_range.mpr (Nat.mod_lt _ (by decide))) T
    (mem_powerset.mpr inter_subset_right) K (mem_Icc.mpr ⟨hlo,hhi⟩)
  have hu : 32 * mass (weight S) a (K+1) ≤ (total T (a%420) (K+1) : ℝ) := by
    rw [←window_sum, mul_sum, total, Nat.cast_sum]
    exact sum_le_sum fun j _ ↦ (periodic_scaled T a j).symm ▸ upper_scaled S (by omega)
  have hl : (total T 0 K : ℝ) = 32*mass (weight S) 0 K := by
    rw [←window_sum,mul_sum,total,Nat.cast_sum]
    exact sum_congr rfl fun j hj ↦ small_exact S (by omega) (by have := mem_range.mp hj; omega)
  have hf : (total T (a%420) (K+1) : ℝ) + 32 ≤ 2*(total T 0 K : ℝ) := by exact_mod_cast he
  linarith

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Finset

/-- For large cutoffs the initial nonsmooth inputs are primes and twice primes. -/
def LastCase : Prop := ∀ (S : Finset ℕ) (y x L : ℕ), (∀ q ∈ S, q.Prime ∧ q ≤ y) →
  y.Prime → y ≤ L → L < 3*y →
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬ smooth y t), weight S t) ≤ mass (weight S) x L

private lemma nonsmooth_iff (S : Finset ℕ) (y x L : ℕ) :
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬ smooth y t), weight S t) ≤ mass (weight S) x L ↔
      -reserve S y L ≤ discrepancy S x L := by
  have he : (∑ t ∈ (window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) +
      reserve S y L = mass (weight S) 0 L := by
    rw [sum_filter, reserve, mass, ← sum_add_distrib, mass]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases h : smooth y t <;> simp [h]
  unfold discrepancy
  constructor <;> intro h <;> linarith

private lemma reserve_full (S : Finset ℕ) {y L : ℕ} (hL : L≤y) :
    reserve S y L = mass (weight S) 0 L := by
  unfold reserve mass
  apply sum_congr rfl
  intro t ht
  have hm := mem_Ioc.mp ht
  have hs : smooth y t := fun p hp ↦ (Nat.le_of_dvd hm.1 (Nat.dvd_of_mem_primeFactors hp)).trans (by omega)
  simp [hs]

private lemma initial_same {S : Finset ℕ} {p L : ℕ} (hn : p∉S) (hL : L<p) :
    mass (weight (insert p S)) 0 L = mass (weight S) 0 L := by
  apply sum_congr rfl
  intro t ht
  have hm := (mem_Ioc.mp ht).2
  simp [weight_insert hn, Nat.factorization_eq_zero_of_lt (show t<p by omega)]

private lemma discrepancy_insert {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p∉S) (x L : ℕ) :
    discrepancy (insert p S) x L = discrepancy S x L -
      (mass (loss S p) (x/p) ((x+L)/p-x/p) - mass (loss S p) 0 (L/p)) := by
  simp only [discrepancy, mass_insert hp hn, Nat.zero_div, zero_add, tsub_zero]
  ring

private lemma short_loss {S : Finset ℕ} {p a K l : ℕ} (hp : p.Prime) (hn : p∉S)
    (hlo : 3≤K) (hhi : K≤7) (hK : K<p) (hl : l=K ∨ l=K+1) :
    mass (loss S p) a l - mass (loss S p) 0 K ≤ reserve (insert p S) p K/2 := by
  obtain ⟨h₁,h₂⟩ := loss_bounds hn (a/p+1)
  have he := quotient_lengths a K l hp.pos hl
  rw [Nat.div_eq_of_lt hK] at he
  have h₂' : mass (loss S p) (a/p) ((a+l)/p-a/p) ≤ 1 := by
    rcases he with h | h
    · simp [h]
    · rw [h, mass_add_one, mass_zero]
      simpa using h₂
  have hm : mass (weight S) a l ≤ mass (weight S) a (K+1) := by
    rcases hl with h | h
    · rw [h,mass_add_one]
      linarith [weight_nonneg S (a+K+1)]
    · rw [h]
  have ht := short_mass S a K hlo hhi
  rw [mass_loss hp hn a l, mass_loss hp hn 0 K, reserve_full _ hK.le, initial_same hn hK]
  simp only [Nat.zero_div,zero_add,tsub_zero,Nat.div_eq_of_lt hK,mass_zero,add_zero]
  linarith

private lemma gap_eq_prev {p L : ℕ} (hp : 3≤p) (h : ¬(p=3 ∧ 8≤L)) : gap p L = gap (p-1) L := by
  unfold gap
  split_ifs <;> first | rfl | omega

private theorem bounds_active (terminal : LastCase) {S : Finset ℕ} {p : ℕ}
    (hP : ∀q∈S, q.Prime ∧ q ≤ p-1) (h₃ : 3≤p) (hp : p.Prime) (hn : p∉S)
    (hOld : Bounds S (p-1)) : Bounds (insert p S) p := by
  intro x L hL
  let K := L/p
  let a := x/p
  let l := (x+L)/p-x/p
  have hl : l=K ∨ l=K+1 := quotient_lengths x L L hp.pos (Or.inl rfl)
  obtain ⟨holdL,holdU⟩ := hOld x L hL
  obtain ⟨hlossL,hlossU⟩ := loss_envelope hp hn hOld K a l hl
  have hD : discrepancy (insert p S) x L = discrepancy S x L -
      (mass (loss S p) a l - mass (loss S p) 0 K) := discrepancy_insert hp hn x L
  have hR : reserve (insert p S) p L = reserve S (p-1) L + reserve (insert p S) p K/2 :=
    reserve_insert hp hn L
  constructor
  · by_cases hfit : L<p
    · rw [reserve_full _ hfit.le,discrepancy]
      linarith [mass_nonneg (weight_nonneg (insert p S)) x L]
    by_cases hterminal : K≤2
    · apply (nonsmooth_iff _ _ _ _).mp
      apply terminal _ _ _ _ _ hp (by omega)
      · have he : L/p < 3 := by omega
        simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hp.pos).mp he
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq'
        · exact ⟨hp, le_rfl⟩
        · exact ⟨(hP q hq').1,(hP q hq').2.trans (Nat.sub_le ..)⟩
    by_cases hs : K≤7 ∧ K<p
    · have hbound := short_loss (a:=a) hp hn (by omega : 3≤K) hs.1 hs.2 hl
      linarith
    · have he : excess p (p-1) K = 0 := by
        by_cases ht : 8≤K
        · by_cases hq : 3≤p-1
          · simp [excess,show K≠0 by omega,hq,ht]
          · simp [excess,show K≠0 by omega,show 2≤p-1 by omega,show 2≤K by omega,show p≤K by omega]
        · simp [excess,show K≠0 by omega,show 2≤p-1 by omega,show 2≤K by omega,show p≤K by omega]
      rw [he] at hlossU
      linarith
  · by_cases hspec : p=3 ∧ 8≤L
    · obtain ⟨rfl,h8⟩ := hspec
      have hK : 2≤K := (Nat.le_div_iff_mul_le (by decide:0<3)).mpr (by omega)
      have hr := reserve_eight S h8
      have hk := reserve_two S hK
      have h₂ := two_discrepancy hP a K
      have h₂' := two_discrepancy hP x L
      have hcredit := loss_lower_credit hp hn hOld K a l hl
      have hg : gap 3 L = 2 := by simp [gap,h8]
      norm_num at hR hcredit
      rw [hg]
      linarith
    · rw [gap_eq_prev h₃ hspec]
      linarith

private theorem bounds_inactive {S : Finset ℕ} {p : ℕ} (h₃ : 3≤p) (hn : p∉S)
    (hOld : Bounds S (p-1)) : Bounds S p := by
  intro x L hL
  obtain ⟨hd₁,hd₂⟩ := hOld x L hL
  have hr := reserve_mono S (Nat.sub_le p 1) L
  refine ⟨by linarith, ?_⟩
  by_cases hh : p=3 ∧ 8≤L
  · obtain ⟨rfl,h₈⟩ := hh
    have hi := reserve_inactive Nat.prime_three hn (by omega : 3≤L)
    have h₁ : gap 3 L = 2 := by simp [gap,h₈]
    have h₂ : gap (3-1) L = 3/2 := by simp [gap,show 2≤L by omega]
    rw [h₁]
    rw [h₂] at hd₂
    linarith
  · rw [gap_eq_prev h₃ hh]
    linarith

theorem bounds_of_lastCase (terminal : LastCase) (y : ℕ) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q≤y) : Bounds S y := by
  induction y generalizing S with
  | zero => exact initial_bounds (by decide) hS
  | succ y ih =>
    by_cases hy : y+1≤2
    · exact initial_bounds hy hS
    · by_cases hnew : y+1∈S
      · have hold (q : ℕ) (hq : q∈S.erase (y+1)) : q.Prime ∧ q≤y := by
          obtain ⟨hn,hm⟩ := mem_erase.mp hq
          obtain ⟨hp,hq'⟩ := hS q hm
          exact ⟨hp,by omega⟩
        have hh := bounds_active terminal (S:=S.erase (y+1)) (p:=y+1) (by simpa using hold)
          (by omega) (hS _ hnew).1 (by simp) (by simpa using ih _ hold)
        simpa [insert_erase hnew] using hh
      · have hold (q : ℕ) (hq : q∈S) : q.Prime ∧ q≤y := by
          obtain ⟨hp,hle⟩ := hS q hq
          have hn : q≠y+1 := fun e ↦ hnew (e ▸ hq)
          exact ⟨hp,by omega⟩
        exact bounds_inactive (by omega) hnew (by simpa using ih _ hold)

theorem nonsmooth_le_of_lastCase (terminal : LastCase) (S : Finset ℕ) (y x L : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y) (hL : 0 < L) :
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬∀ q ∈ t.primeFactors, q ≤ y), weight S t) ≤
      ∑ t ∈ window x L, weight S t :=
  (nonsmooth_iff S y x L).mpr ((bounds_of_lastCase terminal y S hS x L hL).1)

end ErdosSuranyi708.GeometricSieve
