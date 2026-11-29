module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.Linarith
public import conjectures.ErdosSuranyi708.Pointwise.Factorial
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-! A modulus-180 bound on primes in a short interval. -/

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset Real

/-- A Chebyshev estimate for the prime count in the last cofactor range. -/
theorem small_prime_count {L : ℕ} (h : 9000000 ≤ L) :
    (Nat.primeCounting (L/3) : ℝ) ≤ (45/1000)*(L:ℝ) := by
  let y := L/3
  let z := y/40
  have hz : 65536 ≤ z := by dsimp [z,y]; omega
  have hzy : z ≤ y := Nat.div_le_self ..
  have lo := Nat.primeCounting_add_le (a:=6) (k:=6) (by decide) (by decide) (z-6)
  rw [show 6+(z-6)=z by omega,show Nat.primeCounting 6=3 by decide +kernel,
    show Nat.totient 6=2 by decide +kernel] at lo
  have small : 3*z.primeCounting ≤ z+9 := by omega
  let T := y.primesLE \ z.primesLE
  have sub : z.primesLE ⊆ y.primesLE := Nat.primesLE_mono hzy
  have hc : T.card + z.primeCounting = y.primeCounting := by
    change (y.primesLE \ z.primesLE).card + _ = _
    rw [card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
    exact Nat.sub_add_cancel (Nat.monotone_primeCounting hzy)
  have log_bound (p : ℕ) (hp : p ∈ T) : 16*log 2 ≤ log p := by
    obtain ⟨hP,hn⟩ := mem_sdiff.mp hp
    have hp' := Nat.prime_of_mem_primesLE hP
    have hlarge : z < p := lt_of_not_ge (fun hh ↦ hn (Nat.mem_primesLE.mpr ⟨hh,hp'⟩))
    have pbig : (2:ℝ)^16 ≤ p := by exact_mod_cast (by omega : 65536 ≤ p)
    have hl := log_le_log (by norm_num : (0:ℝ) < 2^16) pbig
    simpa using hl
  have hh : (T.card : ℝ) * (16*log 2) ≤ log 4 * y := by
    calc
      _ = ∑ _p ∈ T, 16*log 2 := by simp
      _ ≤ ∑ p ∈ T, log p := sum_le_sum log_bound
      _ ≤ ∑ p ∈ y.primesLE, log p := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun p hp _ ↦ log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
      _ = Chebyshev.theta y := (Chebyshev.theta_eq_sum_primesLE_log y).symm
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
  have hlog : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^(2:ℕ) by norm_num, log_pow]; norm_num
  rw [hlog] at hh
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl : 8*(T.card:ℝ) ≤ y := by
    apply le_of_not_gt
    intro contra
    have strict := mul_lt_mul_of_pos_right contra h2
    linarith
  have hnat : 8*T.card ≤ y := by exact_mod_cast hl
  have total : 200*y.primeCounting ≤ 9*L := by
    dsimp only [y,z] at *
    omega
  exact (by exact_mod_cast total : (200:ℝ)*y.primeCounting ≤ 9*L) |> fun bound ↦ by
    change (y.primeCounting : ℝ) ≤ _
    linarith

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Finset Real

private def den : Fin 16 → ℕ := ![1,2,3,4,5,6,9,10,12,15,18,20,30,36,60,180]
private def coeff : Fin 16 → ℤ := ![2,-1,-5,-1,-2,4,1,1,-1,2,-2,1,-1,1,-2,-2]

private theorem den_spec : ∀ i, 0 < den i ∧ den i ∣ 180 := by decide

private def kernel (u : ℕ) : ℤ := ∑ i, coeff i * ((u / den i : ℕ) : ℤ)

private theorem kernel_mod (n : ℕ) : kernel n = kernel (n%180) := by
  have h (i) : n / den i = n % 180 / den i + (180 / den i) * (n / 180) := by
    conv_lhs => rw [← Nat.mod_add_div n 180]
    rw [show 180 * (n/180) = den i * ((180/den i)*(n/180)) by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' (den_spec i).2]]
    exact Nat.add_mul_div_left _ _ (den_spec i).1
  unfold kernel
  simp only [h, Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
  have hz : (∑ i, coeff i * ((180/den i : ℕ):ℤ)) = 0 := by decide
  rw [hz, zero_mul, add_zero]

set_option maxRecDepth 16000 in
private theorem kernel_nonneg (n : ℕ) : 0 ≤ kernel n := by
  have hf : ∀ i : Fin 180, 0 ≤ kernel i := by decide +kernel
  rw [kernel_mod]
  exact hf ⟨n%180, Nat.mod_lt _ (by decide)⟩

private theorem kernel_one : kernel 1 = 2 := by decide
private theorem kernel_two : kernel 2 = 3 := by decide

private theorem kernel_factorial (n : ℕ) :
    (∑ q ∈ Icc 1 n, (kernel (n/q) : ℝ)*ArithmeticFunction.vonMangoldt q) =
      ∑ i, (coeff i : ℝ)*log ((n/den i).factorial : ℝ) := by
  simp only [kernel, Int.cast_sum, Int.cast_mul, Int.cast_natCast, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← log_factorial_floor (n/den i) n (Nat.div_le_self ..), mul_sum]
  apply sum_congr rfl
  intro q _
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm q (den i), ← Nat.div_div_eq_div_mul]
  ring

private def twos : Fin 16 → ℕ := ![0,1,0,2,0,1,0,1,2,0,1,2,1,2,2,2]
private def threes : Fin 16 → ℕ := ![0,0,1,0,0,1,2,0,1,1,2,0,1,2,1,2]
private def fives : Fin 16 → ℕ := ![0,0,0,0,1,0,0,1,0,1,0,1,1,0,1,1]

private theorem den_log (i : Fin 16) : log (den i) = twos i * log 2 +
    threes i * log 3 + fives i * log 5 := by
  have factor : ∀ j, den j = 2 ^ twos j * 3 ^ threes j * 5 ^ fives j := by decide
  rw [factor i]
  simp [Nat.cast_mul, Nat.cast_pow, Real.log_mul, Real.log_pow]

private theorem entropy_bounds :
    (∑ i, (coeff i : ℝ)/den i) = 0 ∧
    (∑ i, -((coeff i : ℝ)/den i) * log (den i)) ≤ 173/100 := by
  have hz : (∑ i, (coeff i : ℝ)/den i) = 0 := by norm_num [Fin.sum_univ_succ, coeff, den]
  refine ⟨hz, ?_⟩
  have e₂ : (∑ i, -((coeff i : ℝ)/den i)*twos i) = 43/90 := by
    norm_num [Fin.sum_univ_succ, coeff, den, twos]
  have e₃ : (∑ i, -((coeff i : ℝ)/den i)*threes i) = 59/60 := by
    norm_num [Fin.sum_univ_succ, coeff, den, threes]
  have e₅ : (∑ i, -((coeff i : ℝ)/den i)*fives i) = 7/36 := by
    norm_num [Fin.sum_univ_succ, coeff, den, fives]
  have p₃ : (3:ℝ)^200 ≤ 2^317 := by exact_mod_cast (show (3:ℕ)^200 ≤ 2^317 by decide +kernel)
  have p₅ : (5:ℝ)^90 ≤ 2^209 := by exact_mod_cast (show (5:ℕ)^90 ≤ 2^209 by decide +kernel)
  have l₃ := Real.log_le_log (by positivity) p₃
  have l₅ := Real.log_le_log (by positivity) p₅
  rw [Real.log_pow, Real.log_pow] at l₃ l₅
  simp only [den_log, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, e₂, e₃, e₅]
  norm_num1 at l₃ l₅
  linarith [Real.log_two_lt_d9]

private theorem kernel_bound {n : ℕ} (hn : 180 ≤ n) :
    (∑ q ∈ Icc 1 n, (kernel (n/q) : ℝ)*ArithmeticFunction.vonMangoldt q) ≤
      173/100*n + 29*(1+log n) := by
  let t (i : Fin 16) := (n:ℝ)/den i
  let model (i : Fin 16) := t i*log (t i)-t i
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have herr (i : Fin 16) : (coeff i : ℝ)*(log ((n/den i).factorial : ℝ)-model i) ≤
      |(coeff i : ℝ)| * (1+log n) := by
    have hi := log_factorial_div_bounds n (den i) (den_spec i).1
      ((Nat.le_of_dvd (by decide) (den_spec i).2).trans hn)
    calc _ ≤ |(coeff i : ℝ)*(log ((n/den i).factorial : ℝ)-model i)| := le_abs_self _
         _ = _ := abs_mul _ _
         _ ≤ _ := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have habs : (∑ i, |(coeff i : ℝ)|) = 29 := by norm_num [coeff, Fin.sum_univ_succ]
  have he : (∑ i, (coeff i : ℝ)*model i) =
      ((n:ℝ)*(log n-1))*(∑ i, (coeff i:ℝ)/den i) +
      n*(∑ i, -((coeff i:ℝ)/den i)*log (den i)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hd : (den i : ℝ) ≠ 0 := by exact_mod_cast (den_spec i).1.ne'
    simp only [model, t, log_div hpos.ne' hd]
    ring
  rw [entropy_bounds.1, mul_zero, zero_add] at he
  have hs := sum_le_sum (s := (univ : Finset (Fin 16))) (fun i _ ↦ herr i)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, habs, he] at hs
  rw [kernel_factorial]
  linarith only [hs, mul_le_mul_of_nonneg_left entropy_bounds.2 hpos.le]

/-- A factorial ratio bounds the primes between L/3 and L.
Primes at most L/2 receive the additional half unit. -/
theorem weighted_large_primes {L : ℕ} (h : 180 ≤ L) :
    (∑ q ∈ (Nat.primesLE L).filter (L/3 < ·),
      (if q ≤ L/2 then (3:ℝ)/2 else 1)*log (q:ℝ)) ≤
    (173/200)*(L:ℝ) + (29/2)*(1+log L) := by
  let S := (Nat.primesLE L).filter (L/3 < ·)
  have hsub : S ⊆ Icc 1 L := by
    intro q hq
    obtain ⟨hm,_⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hm).one_le, Nat.le_of_mem_primesLE hm⟩
  have he (q : ℕ) (hq : q ∈ S) :
      (kernel (L/q) : ℝ)*ArithmeticFunction.vonMangoldt q =
      2*((if q ≤ L/2 then (3:ℝ)/2 else 1)*log (q:ℝ)) := by
    obtain ⟨hp,hs⟩ := mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primesLE hp
    have hl := Nat.le_of_mem_primesLE hp
    have small : L < q*3 := (Nat.div_lt_iff_lt_mul (by decide)).mp hs
    have hlo : 1 ≤ L/q := (Nat.one_le_div_iff hprime.pos).2 hl
    have hhi : L/q < 3 := (Nat.div_lt_iff_lt_mul hprime.pos).2 (by simpa [Nat.mul_comm] using small)
    rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
    split_ifs with hhalf
    · have htwo : L/q = 2 := by
        have hm := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp hhalf
        have : 2 ≤ L/q := (Nat.le_div_iff_mul_le hprime.pos).2 (by simpa [Nat.mul_comm] using hm)
        omega
      rw [htwo, kernel_two]
      push_cast
      ring
    · have hone : L/q = 1 := by
        have hm := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mp (Nat.lt_of_not_ge hhalf)
        have : L/q < 2 := (Nat.div_lt_iff_lt_mul hprime.pos).2 (by simpa [Nat.mul_comm] using hm)
        omega
      rw [hone, kernel_one]
      push_cast
      ring
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun q ↦ (kernel (L/q) : ℝ)*
    ArithmeticFunction.vonMangoldt q) hsub (fun q _ _ ↦ mul_nonneg
      (by exact_mod_cast kernel_nonneg (L/q)) ArithmeticFunction.vonMangoldt_nonneg)
  rw [sum_congr rfl he, ← mul_sum] at hle
  change (∑ q ∈ S, _) ≤ _
  linarith only [hle, kernel_bound h]

end ErdosSuranyi708.GeometricSieve
