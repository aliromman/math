module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import conjectures.ErdosSuranyi708.Pointwise.PrimeCounts
public import Mathlib.NumberTheory.PrimeCounting
public import conjectures.ErdosSuranyi708.Pointwise.Profiles
import Mathlib.Tactic.NormNum


/-! The last cofactor comparison for lengths at least 9,000,000. -/

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Real

private theorem log_lower {x : ℝ} (r k : ℕ) (hk : 0 < k)
    (he : (2.719 : ℝ)^r ≤ x^k) : (r:ℝ)/k ≤ log x := by
  have hp := (pow_le_pow_left₀ (exp_pos 1).le (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 2.719)) r).trans he
  have hh := log_le_log (pow_pos (exp_pos 1) r) hp
  rw [log_pow,log_exp,log_pow] at hh
  apply (div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr
  linarith

theorem large_log_floor {L : ℕ} (hL : 9000000 ≤ L) :
    2.70 ≤ log (log ((L/3 : ℕ) : ℝ)) := by
  have hn : (3000000:ℝ) ≤ ((L/3:ℕ):ℝ) := by exact_mod_cast (by omega : 3000000 ≤ L/3)
  have h₁ := log_lower (x := 3000000) 149 10 (by decide) (by norm_num)
  have h₂ := log_lower (x := 14.9) 27 10 (by decide) (by norm_num)
  norm_num at h₁ h₂
  have hlog := log_le_log (by norm_num : (0:ℝ)<3000000) hn
  linarith only [h₂.trans (log_le_log (by norm_num) (h₁.trans hlog))]

theorem entropy_error {L : ℕ} (hL : 9000000 ≤ L) :
    (173/200)*(L:ℝ)+(29/2)*(1+log L) ≤ 0.866*L := by
  have hl : (9000000:ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0:ℝ)<L := lt_of_lt_of_le (by norm_num) hl
  have hb := log_le_log (by norm_num : (0:ℝ)<9000000) (show (9000000:ℝ) ≤ 2^24 by norm_num)
  rw [log_pow] at hb
  norm_num at hb
  have hh := log_le_sub_one_of_pos (div_pos hpos (by norm_num : (0:ℝ)<9000000))
  rw [log_div hpos.ne' (by norm_num)] at hh
  linarith [log_two_lt_d9]

noncomputable def density : ℝ := 191/200
noncomputable def supportPoint (z e : ℝ) : ℝ := (log z+1.15-e)/density

theorem support_size {z e : ℝ} (hz : 2.70 ≤ log z) (he : e ≤ 1) :
    5/2 ≤ supportPoint z e := by unfold supportPoint density; linarith

theorem support_cost {u : ℝ} (hu : 5/2 ≤ u) :
    exp (-log 2*u) * (1+(u+3)*log 2) ≤ 1 := by
  have hk : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h := add_one_le_exp (log 2*(u-2))
  have hid : exp (log 2*u) = 4*exp (log 2*(u-2)) := by
    rw [show log 2*u = (log 2+log 2)+log 2*(u-2) by ring,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    ring
  have hb : 1+(u+3)*log 2 ≤ exp (log 2*u) := by
    rw [hid]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hk,log_two_lt_d9]
  rw [neg_mul,exp_neg]
  simpa [div_eq_inv_mul] using (div_le_iff₀ (exp_pos (log 2*u))).mpr (by simpa using hb)

/-- This estimate holds for both choices of the prime 2. -/
theorem support_mass {z e : ℝ} (hz : 0 < z) (hz' : 2.70 ≤ log z) (he : 0 ≤ e) :
    0.866*(1+e/3) ≤ density*z*exp (-log 2*supportPoint z e) := by
  have hk' : log 2 ≤ 0.6932 := log_two_lt_d9.le.trans (by norm_num)
  have hbase : -0.095 ≤ log z-log 2*supportPoint z 0 := by
    unfold supportPoint density
    have hh := mul_le_mul_of_nonneg_right hk' (show 0 ≤ log z+1.15 by linarith)
    linarith
  have hneg : 0.866 ≤ density * exp (log z-log 2*supportPoint z 0) := by
    have hpair : exp (-0.095 : ℝ) = exp (-0.0475 : ℝ)^2 := by
      rw [show (-0.095:ℝ) = -0.0475 + -0.0475 by norm_num,exp_add,pow_two]
    have hhalf := add_one_le_exp (-0.0475 : ℝ)
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤ -0.0475+1) hhalf 2
    have hmon := exp_le_exp.mpr hbase
    rw [hpair] at hmon
    unfold density
    nlinarith
  have heq : density*z*exp (-log 2*supportPoint z e) =
      (density*exp (log z-log 2*supportPoint z 0))*(exp (log 2*e/density)) := by
    have hx : log z + (-log 2*supportPoint z e) =
        (log z-log 2*supportPoint z 0) + log 2*e/density := by unfold supportPoint density; ring
    calc
      _ = density*(exp (log z)*exp (-log 2*supportPoint z e)) := by rw [exp_log hz,mul_assoc]
      _ = _ := by rw [←exp_add,hx,exp_add,mul_assoc]
  rw [heq]
  have hc : 1+e/3 ≤ exp (log 2*e/density) := by
    have hh := add_one_le_exp (log 2*e/density)
    have hl : 1/3 ≤ log 2 / density := by unfold density; linarith [log_two_gt_d9]
    calc
      1+e/3 = 1+(1/3)*e := by ring
      _ ≤ 1+(log 2/density)*e := add_le_add_right (mul_le_mul_of_nonneg_right hl he) 1
      _ = log 2*e/density+1 := by ring
      _ ≤ _ := hh
  exact mul_le_mul hneg hc (by linarith) (mul_nonneg (by norm_num [density]) (exp_pos _).le)

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Real Finset

private theorem upper_count {n m : ℕ} (hm : m ≤ n) :
    (n.primesLE.filter (m < ·)).card = n.primeCounting-m.primeCounting := by
  have he : n.primesLE.filter (m < ·) = n.primesLE \ m.primesLE := by
    ext q
    simp only [mem_filter,mem_sdiff,Nat.mem_primesLE]
    by_cases h : q.Prime <;> simp [h]
  rw [he,card_sdiff_of_subset (Nat.primesLE_mono hm),Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

theorem source_kernel {L : ℕ} (hL : 180 ≤ L) :
    ((((L.primeCounting-(L/3).primeCounting:ℕ):ℝ) +
     (((L/2).primeCounting-(L/3).primeCounting:ℕ):ℝ)/2) *
      log ((L/3:ℕ):ℝ)) ≤ (173/200)*(L:ℝ)+(29/2)*(1+log L) := by
  let n := L/3
  let A := L.primesLE.filter (n<·)
  let z := log (n:ℝ)
  let f (p : ℕ) : ℝ := if p≤L/2 then 3/2 else 1
  have he (p) : f p = 1 + (if p ≤ L/2 then (1/2:ℝ) else 0) := by
    unfold f; split <;> norm_num
  have hB : A.filter (·≤L/2) = (L/2).primesLE.filter (n<·) := by
    ext p
    simp only [A,mem_filter,Nat.mem_primesLE]
    by_cases h : p.Prime <;> simp [h]
    omega
  have es : (∑ p∈A, f p) =
      ((L.primeCounting-n.primeCounting:ℕ):ℝ) + (((L/2).primeCounting-n.primeCounting:ℕ):ℝ)/2 := by
    simp_rw [he, sum_add_distrib, ←sum_filter]
    rw [sum_const,sum_const,hB,upper_count (by dsimp [n]; omega)]
    rw [upper_count (show n ≤ L/2 by dsimp [n]; omega)]
    simp [nsmul_eq_mul]
    ring
  have hlog (p : ℕ) (hp : p ∈ A) : z ≤ log (p:ℝ) :=
    log_le_log (by dsimp [n]; exact_mod_cast (by omega : 0<L/3))
      (by exact_mod_cast (mem_filter.mp hp).2.le)
  have hweight (p : ℕ) : 0 ≤ f p := by dsimp [f]; split <;> norm_num
  change (((L.primeCounting-n.primeCounting:ℕ):ℝ) + _/2)*z ≤ _
  calc
    _ = ∑ p∈A, f p*z := by rw [←sum_mul,es]
    _ ≤ ∑ p∈A, f p*log p := sum_le_sum fun p h ↦
      mul_le_mul_of_nonneg_left (hlog p h) (hweight p)
    _ ≤ _ := weighted_large_primes hL

/-- Removing each prime between the two cutoffs decreases the rough source
by at least one. The factor for the prime 2 is exact. -/
theorem source_and_primes {L y : ℕ} (hL : 9000000 ≤ L) (hy : y ≤ L) (hy' : L/3 ≤ y)
    (S : Finset ℕ) :
    ((((L.primeCounting-y.primeCounting:ℕ):ℝ) +
      (if 2 ∈ S then (((L/2).primeCounting-y.primeCounting:ℕ):ℝ)/2 else
        (((L/2).primeCounting-y.primeCounting:ℕ):ℝ))) +
        ((y.primeCounting-(L/3).primeCounting:ℕ):ℝ)) * log ((L/3:ℕ):ℝ) ≤
    0.866*(1 + (if 2 ∈ S then (0:ℝ) else 1)/3)*L := by
  let n := L/3
  let z := log (n:ℝ)
  have hz : 0 ≤ z := log_nonneg (by dsimp [n]; exact_mod_cast (by omega : 1≤L/3))
  have pe := Nat.monotone_primeCounting hy'
  have py := Nat.monotone_primeCounting hy
  have he : ((L.primeCounting-y.primeCounting:ℕ):ℝ) + ((y.primeCounting-n.primeCounting:ℕ):ℝ) =
      ((L.primeCounting-n.primeCounting:ℕ):ℝ) := by
    exact_mod_cast (by dsimp only [n]; omega :
      L.primeCounting-y.primeCounting+(y.primeCounting-n.primeCounting)=L.primeCounting-n.primeCounting)
  have hb : (((L/2).primeCounting-y.primeCounting:ℕ):ℝ) ≤ (((L/2).primeCounting-n.primeCounting:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_left pe _)
  have hab : (((L/2).primeCounting-n.primeCounting:ℕ):ℝ) ≤ ((L.primeCounting-n.primeCounting:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.div_le_self ..)) _)
  have hh := (source_kernel (L:=L) (by omega)).trans (entropy_error hL)
  change (((L.primeCounting-n.primeCounting:ℕ):ℝ)+_/2)*z ≤ _ at hh
  by_cases hs : 2∈S
  · simp only [hs,ite_true,zero_div,add_zero,mul_one]
    apply le_trans (mul_le_mul_of_nonneg_right _ hz) hh
    linarith only [he,hb]
  · simp only [hs,ite_false]
    have he' : (0.866:ℝ)*(1+1/3)*L = (4/3)*(0.866*L) := by ring
    rw [he']
    have hsum : ((L.primeCounting-y.primeCounting:ℕ):ℝ) +
          (((L/2).primeCounting-y.primeCounting:ℕ):ℝ) + ((y.primeCounting-n.primeCounting:ℕ):ℝ) ≤
          (4/3) * (((L.primeCounting-n.primeCounting:ℕ):ℝ) +
            (((L/2).primeCounting-n.primeCounting:ℕ):ℝ)/2) := by linarith only [he,hb,hab]
    refine (mul_le_mul_of_nonneg_right hsum hz).trans ?_
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4/3)

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Finset

theorem valuation_budget_le {p : ℕ} (hp : p.Prime) (L : ℕ) :
    (L.factorial.factorization p : ℝ) ≤ L * (1/((p:ℝ)-1)) := by
  have h₁ := Nat.factorization_factorial_le_div_pred hp L
  have h₂ := Nat.div_mul_le_self L (p-1)
  have h₃ : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hle : (L.factorial.factorization p : ℝ)*((p:ℝ)-1) ≤ L := by
    rw [← Nat.cast_one (R:=ℝ), ←Nat.cast_sub hp.one_lt.le, ← Nat.cast_mul]
    exact_mod_cast (Nat.mul_le_mul_right (p-1) h₁).trans h₂
  simpa [div_eq_mul_inv] using (le_div_iff₀ h₃).mpr hle

/-- The extra primes above L/3 can each add at most three valuation units. -/
theorem large_budget {L y : ℕ} (hL : 9000000 ≤ L) (hy : L/3 ≤ y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y)
    (T : Finset ℕ) (hpos : ∀ t ∈ T, t ≠ 0)
    (hc : ∀ p ∈ y.primesLE, ∀ j, (T.filter (p^j ∣ ·)).card ≤ L/p^j) :
    (∑ t ∈ T, ((∑ p ∈ S, t.factorization p : ℕ) : ℝ)) ≤
      L*((∑ p ∈ (L/3).primesLE, 1/((p:ℝ)-1)) - (if 2 ∈ S then 0 else 1)) +
      3*((y.primeCounting-(L/3).primeCounting:ℕ):ℝ) := by
  classical
  let P := (L/3).primesLE
  let A := S.filter (·∈P)
  let D := S.filter (·∉P)
  let f := fun p : ℕ ↦ (L.factorial.factorization p : ℝ)
  let z := fun p : ℕ ↦ 1/((p:ℝ)-1)
  have hsum : (∑ t ∈ T, ((∑ p ∈ S, t.factorization p : ℕ) : ℝ)) ≤ ∑ p∈S, f p := by
    push_cast
    rw [sum_comm]
    refine sum_le_sum fun p hp ↦ ?_
    rw [←Nat.cast_sum]
    dsimp only [f]
    exact_mod_cast valuation_sum_le_factorial (hS p hp).1 hpos
      (hc p (Nat.mem_primesLE.mpr ⟨(hS p hp).2,(hS p hp).1⟩))
  have hsplit : (∑p∈S, f p) = (∑p∈A, f p)+(∑p∈D, f p) :=
    (sum_filter_add_sum_filter_not S (fun p ↦ p∈P) f).symm
  have hA : A ⊆ P := fun p hp ↦ (mem_filter.mp hp).2
  have hz {p : ℕ} (hp : p∈P) : 0 ≤ z p := by
    have h' : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    dsimp [z]
    positivity
  have hcost : (∑p∈A, f p) ≤ (L:ℝ) * ∑p∈A, z p := by
    rw [mul_sum]
    exact sum_le_sum fun p hp ↦ valuation_budget_le (hS p (mem_filter.mp hp).1).1 L
  have hsmall : (∑p∈A, z p) ≤ (∑p∈P, z p) - (if 2∈S then 0 else 1) := by
    by_cases h₂ : 2∈S
    · simp only [h₂,ite_true,sub_zero]
      exact sum_le_sum_of_subset_of_nonneg hA (fun p hp _ ↦ hz hp)
    · simp only [h₂,ite_false]
      have h₂P : 2∈P := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
      have hs : A ⊆ P.erase 2 := by
        intro p hp
        exact mem_erase.mpr ⟨fun he ↦ h₂ (he ▸ (mem_filter.mp hp).1), hA hp⟩
      have he := sum_le_sum_of_subset_of_nonneg (f:=z) hs (fun p hp _ ↦ hz (mem_of_mem_erase hp))
      have hadd := sum_erase_add P z h₂P
      have hz₂ : z 2=1 := by norm_num [z]
      linarith
  have hd (p : ℕ) (hp : p∈D) : f p ≤ 3 := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hp
    obtain ⟨hpp,hpy⟩ := hS p hs
    have hgt : L/3<p := lt_of_not_ge (fun h ↦ hn (Nat.mem_primesLE.mpr ⟨h,hpp⟩))
    have hx : L/(p-1)<4 := (Nat.div_lt_iff_lt_mul (by omega : 0<p-1)).mpr (by omega)
    dsimp only [f]
    exact_mod_cast (Nat.factorization_factorial_le_div_pred hpp L).trans (show L/(p-1)≤3 by omega)
  have hD : D ⊆ y.primesLE \ P := by
    intro p hp
    obtain ⟨hs,hn⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(hS p hs).2,(hS p hs).1⟩,hn⟩
  have hcard := card_le_card hD
  rw [card_sdiff_of_subset (Nat.primesLE_mono hy),Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hcard
  have hcard' : (D.card:ℝ) ≤ ((y.primeCounting-(L/3).primeCounting:ℕ):ℝ) := by exact_mod_cast hcard
  have hterms := sum_le_sum hd
  simp only [sum_const,nsmul_eq_mul] at hterms
  have hsmall' := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α:=ℝ) L)
  rw [hsplit] at hsum
  change (∑ t ∈ T, ((∑ p ∈ S, t.factorization p : ℕ) : ℝ)) ≤
    L*((∑ p∈P, z p)-(if 2∈S then 0 else 1)) + 3*((y.primeCounting-(L/3).primeCounting:ℕ):ℝ)
  linarith only [hsum,hcost,hsmall',hterms,hcard']

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Finset Real

private theorem tangent_sum (S T : Finset ℕ) (u : ℝ) :
    exp (-log 2*u) * ((1+log 2*u)*T.card -
      log 2*∑ t∈T, ((∑ p ∈ S, t.factorization p : ℕ):ℝ)) ≤
    ∑ t∈T, weight S t := by
  have site (t : ℕ) : exp (-log 2*u) *
      (1+log 2*u-log 2*((∑ p∈S, t.factorization p:ℕ):ℝ)) ≤ weight S t := by
    let j := ∑ p∈S, t.factorization p
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (log 2*(u-(j:ℝ))))
      (exp_pos (-log 2*u)).le
    rw [←exp_add,show -log 2*u+log 2*(u-(j:ℝ)) = (j:ℝ)*(-log 2) by ring,
      exp_nat_mul, exp_neg, exp_log (by norm_num : (0:ℝ)<2)] at he
    change _ ≤ (1/2:ℝ)^j
    simpa only [one_div] using
      (show exp (-log 2*u)*(1+log 2*u-log 2*(j:ℝ)) ≤ (2:ℝ)⁻¹^j by linarith only [he])
  have hs := sum_le_sum (s:=T) (fun t _ ↦ site t)
  rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,mul_comm (T.card:ℝ)] at hs
  exact hs

private theorem affine_lower {L u N Q D W : ℝ} (hN : density*L ≤ N+D)
    (hQ : Q ≤ density*L*u+3*D) (hD : 0 ≤ D) (hu : 5/2 ≤ u)
    (hT : exp (-log 2*u) * ((1+log 2*u)*N-log 2*Q) ≤ W) :
    density*L*exp (-log 2*u) ≤ W + D := by
  let k := log 2
  let E := exp (-log 2*u)
  have hk : 0 ≤ k := log_nonneg (by norm_num)
  have hE : 0 ≤ E := (exp_pos _).le
  have hs : 0 ≤ 1+k*u := by nlinarith [mul_nonneg hk (show 0≤u by linarith)]
  have hN' := mul_le_mul_of_nonneg_left hN hs
  have hQ' := mul_le_mul_of_nonneg_left hQ hk
  have hbase : density*L ≤ ((1+k*u)*N - k*Q) + (1+(u+3)*k)*D := by
    nlinarith only [hN',hQ']
  have hc := mul_le_mul_of_nonneg_right (support_cost hu) hD
  change E * (1+(u+3)*k)*D ≤ 1*D at hc
  have hh := mul_le_mul_of_nonneg_left hbase hE
  change E * ((1+k*u)*N-k*Q) ≤ W at hT
  change density*L*E ≤ _
  linarith only [hh,hc,hT]

/-- The reciprocal sum and the weighted count of large primes close the last cofactor case. -/
theorem large_window
    (recip : ∀ {n : ℕ}, 3000000 ≤ n →
      (∑ p∈n.primesLE, 1/((p:ℝ)-1)) ≤ log (log (n:ℝ)) + 1.15)
    (S : Finset ℕ) (y x L : ℕ) (hS : ∀p∈S, p.Prime ∧ p≤y) (hp : y.Prime)
    (hy : y≤L) (h₃ : L<3*y) (hL : 9000000 ≤ L) :
    (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  classical
  let n := L/3
  let z := log (n:ℝ)
  let e : ℝ := if 2∈S then 0 else 1
  let u := supportPoint z e
  let D : ℝ := ((y.primeCounting-n.primeCounting : ℕ):ℝ)
  let src : ℝ := ((L.primeCounting-y.primeCounting:ℕ):ℝ) +
      (if 2∈S then (((L/2).primeCounting-y.primeCounting:ℕ):ℝ)/2 else
        (((L/2).primeCounting-y.primeCounting:ℕ):ℝ))
  have hn : 3000000 ≤ n := by dsimp [n]; omega
  have hny : n ≤ y := by dsimp [n]; omega
  have hpos : (0:ℝ) < L := by exact_mod_cast (by omega : 0<L)
  have hz : 0<z := log_pos (by exact_mod_cast (by omega : 1<n))
  have hz' : 2.70 ≤ log z := large_log_floor hL
  have he : 0 ≤ e ∧ e ≤ 1 := by dsimp [e]; split <;> norm_num
  have hu : 5/2 ≤ u := support_size hz' he.2
  have hsource : src+D ≤ density*L*exp (-log 2*u) := by
    have h₁ := source_and_primes hL hy hny S
    change (src+D)*z ≤ 0.866*(1+e/3)*L at h₁
    have h₂ := mul_le_mul_of_nonneg_right (support_mass hz hz' he.1) hpos.le
    apply le_of_mul_le_mul_right (a := z) _ hz
    linarith only [h₁,h₂]
  obtain ⟨T,hT,hcard,hlevels⟩ := exists_bounded_levels y.primesLE
    (fun p h ↦ (Nat.mem_primesLE.mp h).2) x L (by omega)
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  have hN : density*L ≤ (T.card:ℝ)+D := by
    have h := small_prime_count hL
    have hnat : L ≤ T.card + (y.primeCounting-n.primeCounting) + n.primeCounting := by
      have := Nat.monotone_primeCounting hny
      omega
    have hr : (L:ℝ) ≤ T.card + D + n.primeCounting := by dsimp only [D]; exact_mod_cast hnat
    dsimp only [n] at hr
    unfold density
    linarith
  have hQ := large_budget hL hny S hS T (fun t ht ↦ (Nat.zero_lt_of_lt (mem_Ioc.mp (hT ht)).1).ne') hlevels
  let Q : ℝ := ∑ t∈T, ((∑ p∈S, t.factorization p:ℕ):ℝ)
  change Q ≤ (L:ℝ)*((∑ p∈n.primesLE, 1/((p:ℝ)-1))-e)+3*D at hQ
  have hsmall := mul_le_mul_of_nonneg_left (sub_le_sub_right (recip hn) e) hpos.le
  have hB : Q ≤ density*L*u+3*D := by
    dsimp only [u,supportPoint,z]
    unfold density at *
    linarith only [hQ,hsmall]
  have hJ := affine_lower hN hB (show 0≤D by dsimp [D]; positivity) hu (tangent_sum S T u)
  have hfull : ∑ t∈T, weight S t ≤ mass (weight S) x L :=
    sum_le_sum_of_subset_of_nonneg hT (fun t _ _ ↦ weight_nonneg S t)
  rw [show (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) = src from
    rough_sum S y L hp.two_le h₃ (fun p hp ↦ (hS p hp).2)]
  linarith only [hJ,hsource,hfull]

end ErdosSuranyi708.GeometricSieve
