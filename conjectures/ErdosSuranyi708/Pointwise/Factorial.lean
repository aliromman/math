module

public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp


/-! Integral bounds for the logarithm of a factorial. -/

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset Real

private theorem adjacent_log {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * (log (n+1) - log n) ≤ 1 ∧
      1 ≤ ((n:ℝ)+1) * (log (n+1) - log n) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have h' : (0:ℝ) < n+1 := by positivity
  have h₁ := log_le_sub_one_of_pos (div_pos h' h)
  have h₂ := log_le_sub_one_of_pos (div_pos h h')
  rw [log_div h'.ne' h.ne'] at h₁
  rw [log_div h.ne' h'.ne'] at h₂
  constructor
  · have := (mul_le_mul_of_nonneg_right h₁ h.le)
    field_simp [h.ne'] at this
    linarith
  · have := (mul_le_mul_of_nonneg_right h₂ h'.le)
    field_simp [h'.ne'] at this
    linarith

/-- Integral bounds for the logarithm of a factorial. -/
theorem log_factorial_bounds (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*log n-n ≤ log (n.factorial : ℝ) ∧
      log (n.factorial : ℝ) ≤ (n:ℝ)*log n-n+1+log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨lo,hi⟩ := adjacent_log hn
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      log_mul (by positivity) (by positivity)]
    constructor <;> nlinarith [ih.1, ih.2]

/-- Replacing a quotient by its integer part costs at most one logarithm. -/
theorem log_factorial_div_bounds (n d : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    let t := (n:ℝ)/d
    |log ((n/d).factorial : ℝ) - (t*log t-t)| ≤ 1+log n := by
  let m := n/d
  let t := (n:ℝ)/d
  have hm : 0 < m := Nat.div_pos hn hd
  have hr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn0 : 0 < n := hd.trans_le hn
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have ht : 0 < t := div_pos (by exact_mod_cast hn0) hd0
  have hlow : (m:ℝ) ≤ t := by
    apply (le_div_iff₀ hd0).2
    exact_mod_cast Nat.div_mul_le_self n d
  have hupp : t < m+1 := by
    apply (div_lt_iff₀ hd0).2
    exact_mod_cast (show n < (m+1)*d by simpa [m, Nat.mul_comm] using Nat.lt_mul_div_succ n hd)
  have htn : t ≤ n := div_le_self (by positivity) (by exact_mod_cast hd)
  have lm := log_le_log hr hlow
  have ln := log_le_log ht htn
  have hp : 0 ≤ log t := log_nonneg (le_trans (by exact_mod_cast hm) hlow)
  have hp' : 0 ≤ log (m:ℝ) := log_nonneg (by exact_mod_cast hm)
  have hl := log_le_sub_one_of_pos (div_pos ht hr)
  rw [log_div ht.ne' hr.ne'] at hl
  have hb := mul_le_mul_of_nonneg_right hl hr.le
  field_simp [hr.ne'] at hb
  have hl' := log_le_sub_one_of_pos (div_pos hr ht)
  rw [log_div hr.ne' ht.ne'] at hl'
  have hb' := mul_le_mul_of_nonneg_right hl' ht.le
  field_simp [ht.ne'] at hb'
  have hsum := log_factorial_bounds m hm
  change |log (m.factorial : ℝ) - (t*log t-t)| ≤ 1+log n
  rw [abs_le]
  constructor
  · nlinarith only [hsum.1, hb, mul_nonneg (sub_nonneg.mpr hupp.le) hp, ln]
  · nlinarith only [hsum.2, lm, ln, hb', mul_nonneg (sub_nonneg.mpr hlow) hp']

/-- Expand a factorial into its prime-power logarithms. -/
theorem log_factorial_floor (n N : ℕ) (hn : n ≤ N) :
    (∑ d ∈ Icc 1 N, ((n/d : ℕ):ℝ)*ArithmeticFunction.vonMangoldt d) =
    log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n h =>
    have hj : n ≤ N := by omega
    have he : (Icc 1 N).filter (· ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      refine ⟨fun h ↦ ⟨h.2, by omega⟩, fun h ↦ ⟨?_, h.1⟩⟩
      exact ⟨Nat.pos_of_dvd_of_pos h.1 (by omega), (Nat.le_of_dvd (by omega) h.1).trans hn⟩
    simp only [Nat.succ_div, Nat.cast_add, add_mul, sum_add_distrib, h hj]
    have ha : (∑ d ∈ Icc 1 N, ((if d ∣ n+1 then 1 else 0 : ℕ):ℝ) *
        ArithmeticFunction.vonMangoldt d) = log (n+1 : ℕ) := by
      rw [← ArithmeticFunction.vonMangoldt_sum, ← he, sum_filter]
      apply sum_congr rfl
      intro d _
      split <;> simp_all
    rw [ha, Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), add_comm]

end ErdosSuranyi708.GeometricSieve
