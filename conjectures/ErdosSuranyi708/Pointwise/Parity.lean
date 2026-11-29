module

public import conjectures.ErdosSuranyi708.Pointwise.Profiles
public import conjectures.ErdosSuranyi708.Pointwise.Sieve

/-! The 2-adic weight of an interval lies above a clipped supporting line. -/

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset

theorem odd_weight (n : ℕ) : weight {2} (2*n+1) = 1 := by
  have hd : ¬2 ∣ 2*n+1 := by omega
  simp [weight, Nat.factorization_eq_zero_of_not_dvd hd]

theorem even_mass (n : ℕ) :
    mass (weight {2}) 0 (2*n) = n + mass (weight {2}) 0 n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, mass_add_one, mass_add_one, ih, mass_add_one (weight {2}) 0 n]
    simp only [zero_add, odd_weight, Nat.cast_succ]
    rw [show 2*n+1+1 = 2*(n+1) by omega, weight_mul _ (by decide) (by omega)]
    have h : weight {2} 2 = 1/2 := by simp [weight, Nat.prime_two.factorization]
    rw [h]
    ring

theorem initial_parity (n : ℕ) :
    2/3*(n:ℝ) ≤ mass (weight {2}) 0 n ∧ mass (weight {2}) 0 n ≤ 2/3*((n:ℝ)+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=0
    · subst n; norm_num
    obtain ⟨hl,hu⟩ := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with hn | hn
    · generalize n/2 = k at *
      rw [hn, even_mass]
      push_cast
      constructor <;> linarith
    · generalize n/2 = k at *
      rw [hn, mass_add_one, zero_add, odd_weight, even_mass]
      push_cast
      constructor <;> linarith

private theorem parity_mass (B : Finset ℕ) (hB : B=∅ ∨ B={2}) (x L : ℕ) :
    let c : ℝ := if 2∈B then 2/3 else 1
    c*(L-2) ≤ mass (weight B) x L ∧ mass (weight B) x L ≤ c*(L+1) := by
  rcases hB with rfl | rfl
  · simp [mass,window]
  · obtain ⟨ha,hb⟩ := discrepancy_singleton Nat.prime_two x L
    obtain ⟨hc,hd⟩ := initial_parity L
    simp only [mem_singleton, ite_true, discrepancy] at *
    constructor <;> linarith

/-- Powers above the supporting line can be cut off at each prime. -/
private lemma clipped_line (P : Finset ℕ) (v : ℕ → ℕ) (k : ℕ) :
    (k+1:ℕ) ≤ (2:ℝ)^k * (1/2:ℝ)^(∑ p ∈ P, v p) + ∑ p ∈ P, (min (k+1) (v p) : ℕ) := by
  by_cases h : ∀ p∈P, v p ≤ k+1
  · have he : (∑ p∈P, (min (k+1) (v p) : ℕ)) = ∑ p∈P,v p :=
      sum_congr rfl fun p hp ↦ min_eq_right (h p hp)
    rw [he]
    let j := ∑ p∈P, v p
    by_cases hj : j ≤ k
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      have hpow : (d:ℝ)+1 ≤ (2:ℝ)^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d))
      change ((k+1:ℕ):ℝ) ≤ (2:ℝ)^k*(1/2:ℝ)^j+j
      rw [hd,pow_add,mul_right_comm,mul_comm ((2:ℝ)^j),←mul_pow]
      norm_num
      linarith
    · change ((k+1:ℕ):ℝ) ≤ (2:ℝ)^k*(1/2:ℝ)^j+j
      have hh : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1≤j by omega)
      push_cast
      linarith [show 0 ≤ (2:ℝ)^k*(1/2:ℝ)^j by positivity]
  · push Not at h
    obtain ⟨p,hp,hv⟩ := h
    have hs := single_le_sum (s:=P) (f:=fun q ↦ (min (k+1) (v q) : ℕ))
      (fun _ _ ↦ Nat.zero_le _) hp
    rw [min_eq_left hv.le] at hs
    exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast hs)

private theorem levels_clip {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0) (K : ℕ) :
    ((Icc 1 K).filter (fun j ↦ p^j ∣ t)).card = min K (t.factorization p) := by
  have he : (Icc 1 K).filter (fun j ↦ p^j ∣ t) = Icc 1 (min K (t.factorization p)) := by
    ext j
    simp [hp.pow_dvd_iff_le_factorization ht, and_assoc]
  simp [he]

theorem level_mass (B : Finset ℕ) (hB : B=∅ ∨ B={2}) {p : ℕ} (hp : p.Prime)
    (hne : p≠2) (x L j : ℕ) :
    (∑ t ∈ window x L, if p^j ∣ t then weight B t else 0) =
      mass (weight B) (x/p^j) ((x+L)/p^j-x/p^j) := by
  rw [←mass_quotients _ _ _ (pow_pos hp.pos j)]
  apply sum_congr rfl
  intro t ht
  split_ifs with hd
  · have hn : p∉B := by rcases hB with rfl | rfl <;> simp [hne]
    obtain ⟨u,rfl⟩ := hd
    have hu : u≠0 := by intro e; simp [e,window] at ht
    rw [weight_mul _ (pow_ne_zero _ hp.ne_zero) hu,weight_prime_pow hp,ite_eq_right hn,
      one_mul,Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
  · rfl

private theorem level_cost (B : Finset ℕ) (hB : B=∅ ∨ B={2}) {p : ℕ} (hp : p.Prime)
    (hne : p≠2) (x L j : ℕ) :
    let c : ℝ := if 2∈B then 2/3 else 1
    (∑ t ∈ window x L, if p^j ∣ t then weight B t else 0) ≤ c*((L/p^j:ℕ)+2) ∧
    (∑ t ∈ window x L, if p^j ∣ t then weight B t else 0) ≤ (L/p^j:ℕ)+1 := by
  rw [level_mass B hB hp hne]
  let l := (x+L)/p^j-x/p^j
  let c : ℝ := if 2∈B then 2/3 else 1
  have hl : (l:ℝ) ≤ (L/p^j:ℕ)+1 := by
    have h := quotient_lengths x L L (pow_pos hp.pos j) (Or.inl rfl)
    exact_mod_cast (show l ≤ L/p^j+1 by rcases h with h | h <;> dsimp [l] <;> omega)
  have h₁ := (parity_mass B hB (x/p^j) l).2
  have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
  have h₂ : mass (weight B) (x/p^j) l ≤ l := by
    calc
      _ ≤ ∑ _t ∈ window (x/p^j) l, (1:ℝ) := sum_le_sum fun t _ ↦ weight_le_one B t
      _ = _ := by simp [window]
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hc),h₂.trans hl⟩

private theorem truncated_factorial (L K : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ j ∈ Icc 1 K, L/p^j ≤ L.factorial.factorization p := by
  let b := max K (Nat.log p L)
  rw [Nat.factorization_factorial hp (show Nat.log p L < b+1 by dsimp [b]; omega)]
  exact sum_le_sum_of_subset (fun j h ↦ mem_Ico.mpr
    ⟨(mem_Icc.mp h).1,by have := (mem_Icc.mp h).2; dsimp [b]; omega⟩)

private theorem prime_cost (B : Finset ℕ) (hB : B=∅ ∨ B={2}) {p : ℕ} (hp : p.Prime)
    (hne : p≠2) (x L K : ℕ) :
    let c : ℝ := if 2∈B then 2/3 else 1
    let Z := ∑ j ∈ Icc 1 K, ∑ t ∈ window x L, if p^j ∣ t then weight B t else 0
    Z ≤ c*(L.factorial.factorization p+2*(K:ℝ)) ∧ Z ≤ L.factorial.factorization p+(K:ℝ) := by
  let c : ℝ := if 2∈B then 2/3 else 1
  have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
  have h₁ := sum_le_sum (s:=Icc 1 K) fun j _ ↦ (level_cost B hB hp hne x L j).1
  have h₂ := sum_le_sum (s:=Icc 1 K) fun j _ ↦ (level_cost B hB hp hne x L j).2
  have hF : (∑ j ∈ Icc 1 K, ((L/p^j:ℕ):ℝ)) ≤ L.factorial.factorization p := by
    exact_mod_cast truncated_factorial L K hp
  simp only [←mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one] at h₁ h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hc), h₂.trans (by linarith)⟩

private theorem site_line (B O : Finset ℕ) (k : ℕ) {t : ℕ} (ht : t ≠ 0)
    (hO : ∀ p∈O, p.Prime) :
    ((k:ℝ)+1)*weight B t ≤ (2:ℝ)^k*(weight B t*weight O t) +
      ∑ p∈O, ∑ j ∈ Icc 1 (k+1), if p^j ∣ t then weight B t else 0 := by
  have h := mul_le_mul_of_nonneg_right (clipped_line O (t.factorization ·) k) (weight_nonneg B t)
  have he (p : ℕ) (hp : p∈O) : (∑ j ∈ Icc 1 (k+1), if p^j ∣ t then weight B t else 0)
      = (min (k+1) (t.factorization p):ℕ)*weight B t := by
    rw [←sum_filter, sum_const, nsmul_eq_mul, levels_clip (hO p hp) ht]
  rw [sum_congr rfl he, ←sum_mul, ←Nat.cast_sum]
  dsimp [weight] at h ⊢
  push_cast at h ⊢
  linarith only [h]

theorem parity_line (S : Finset ℕ) (x L k : ℕ) (hS : ∀p∈S, p.Prime) :
    let B : Finset ℕ := if 2∈S then {2} else ∅
    ((k:ℝ)+1)*mass (weight B) x L ≤ (2:ℝ)^k*mass (weight S) x L +
      ∑ p∈S.erase 2, ∑ j ∈ Icc 1 (k+1), ∑ t∈window x L, if p^j ∣ t then weight B t else 0 := by
  classical
  let B : Finset ℕ := if 2∈S then {2} else ∅
  let O := S.erase 2
  have hO (p : ℕ) (hp : p∈O) := hS _ (mem_of_mem_erase hp)
  have hs (t : ℕ) : weight B t*weight O t = weight S t := by
    by_cases h : 2∈S
    · rw [show B={2} by simp [B,h]]
      have he : weight S t = (1/2:ℝ)^(t.factorization 2)*weight O t := by
        conv_lhs => rw [←insert_erase h,weight_insert (notMem_erase 2 S)]
      rw [he]
      simp [weight]
    · simp [B,O,h]
  have hline := sum_le_sum (s:=window x L) fun t ht ↦ site_line B O k
    (Nat.zero_lt_of_lt (mem_Ioc.mp ht).1).ne' hO
  let Z (p : ℕ) := ∑ j ∈ Icc 1 (k+1), ∑ t ∈ window x L, if p^j ∣ t then weight B t else 0
  have flip : (∑ t ∈ window x L, ∑ p∈O, ∑ j ∈ Icc 1 (k+1),
      if p^j ∣ t then weight B t else 0) = ∑ p∈O, Z p := by
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_comm
  simp only [hs, sum_add_distrib, ←mul_sum] at hline
  rw [flip] at hline
  exact hline

/-- The binary weight changes the cost of every odd prime level by the same mean factor. -/
theorem parity_budget (S : Finset ℕ) (x L y k : ℕ) (hm : L/3 ≤ y)
    (hS : ∀ p ∈ S, p.Prime ∧ p≤y) (hL : 12≤L) :
    let c : ℝ := if 2∈S then 2/3 else 1
    let D : ℝ := ((y.primeCounting-(L/3).primeCounting:ℕ):ℝ)
    c*((k+1:ℕ)*(L-2)-oddUnits L (L/3)-2*(k+1:ℕ)*(L/3).primeCounting) ≤
      (2:ℝ)^k*mass (weight S) x L + ((k:ℝ)+4)*D := by
  classical
  let B : Finset ℕ := if 2∈S then {2} else ∅
  let O := S.erase 2
  let m := L/3
  let K := k+1
  let c : ℝ := if 2∈S then 2/3 else 1
  have hB : B=∅ ∨ B={2} := by dsimp [B]; split <;> simp
  have h₂ : 2∈B ↔ 2∈S := by dsimp [B]; split <;> simp_all
  have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
  have hO (p : ℕ) (hp : p∈O) := (hS p (mem_of_mem_erase hp)).1
  let Z (p : ℕ) := ∑ j ∈ Icc 1 K, ∑ t ∈ window x L, if p^j ∣ t then weight B t else 0
  have hline := parity_line S x L k (fun p hp ↦ (hS p hp).1)
  have hbase := (parity_mass B hB x L).1
  simp only [h₂] at hbase
  have hbase' := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ (k:ℝ)+1)
  let A := O.filter (· ≤ m)
  let E := O.filter (fun p ↦ ¬p≤m)
  have hAE : (∑p∈O,Z p) = (∑p∈A,Z p)+(∑p∈E,Z p) := (sum_filter_add_sum_filter_not ..).symm
  have small : A ⊆ m.primesLE.erase 2 := fun p hp ↦ mem_erase.mpr
    ⟨(mem_erase.mp (mem_filter.mp hp).1).1,Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,hO _ (mem_filter.mp hp).1⟩⟩
  have big : E ⊆ y.primesLE \ m.primesLE := by
    intro p hp
    obtain ⟨ho,hm'⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(hS _ (mem_of_mem_erase ho)).2,hO _ ho⟩,
      fun h ↦ hm' (Nat.le_of_mem_primesLE h)⟩
  let F := L.factorial.factorization
  have hQ : (∑p∈A, (F p:ℝ)) ≤ oddUnits L m := by exact_mod_cast sum_le_sum_of_subset (f:=F) small
  have hN : (A.card:ℝ) ≤ m.primeCounting := by
    exact_mod_cast (card_le_card (small.trans (erase_subset ..))).trans_eq (Nat.primesLE_card_eq_primeCounting _)
  have hD := card_le_card big
  rw [card_sdiff_of_subset (Nat.primesLE_mono hm), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hD
  have hA := sum_le_sum (s:=A) fun p hp ↦
    (prime_cost B hB (hO _ (mem_filter.mp hp).1) (mem_erase.mp (mem_filter.mp hp).1).1 x L K).1
  simp only [h₂, ←mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hA
  have hE := sum_le_sum (s:=E) (g:=fun _ ↦ (K:ℝ)+3) fun p hp ↦ by
    obtain ⟨ho,hm'⟩ := mem_filter.mp hp
    have hdiv : L/(p-1) < 4 := (Nat.div_lt_iff_lt_mul (by dsimp [m] at hm'; omega)).mpr
      (by dsimp [m] at hm'; omega)
    have hf : (F p:ℝ) ≤ 3 := by exact_mod_cast
      (Nat.factorization_factorial_le_div_pred (hO p ho) L).trans (show L/(p-1)≤3 by omega)
    exact (prime_cost B hB (hO p ho) (mem_erase.mp ho).1 x L K).2.trans (by dsimp [F] at hf; linarith)
  simp only [sum_const,nsmul_eq_mul] at hE
  have hcQ := mul_le_mul_of_nonneg_left hQ hc
  have hcN := mul_le_mul_of_nonneg_right hN (by positivity : 0≤c*(2*(K:ℝ)))
  have hED := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD : (E.card:ℝ) ≤
    ((y.primeCounting-m.primeCounting:ℕ):ℝ)) (by positivity : 0≤(K:ℝ)+3)
  change ((k:ℝ)+1)*mass (weight B) x L ≤ (2:ℝ)^k * mass (weight S) x L + ∑ p∈O, Z p at hline
  rw [hAE] at hline
  change ∑p∈A,Z p ≤ c*(_ + _) at hA
  change ∑p∈E,Z p ≤ _ at hE
  change ((k:ℝ)+1)*(c*((L:ℝ)-2)) ≤ ((k:ℝ)+1)*mass (weight B) x L at hbase'
  dsimp only [K, F, m, c] at *
  push_cast at *
  linarith only [hline,hbase',hA,hE,hcQ,hcN,hED]

end ErdosSuranyi708.GeometricSieve
