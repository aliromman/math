module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Factorization.Basic


/-! The product of a prescribed set of prime powers, and its factorization. -/

@[expose] public section

namespace ErdosSuranyi708
open Finset

/-- The product of the prescribed prime powers. -/
def bucketDivisor (A : Finset ℕ) (j : ℕ → ℕ) : ℕ := ∏ r ∈ A, r ^ (j r)

lemma bucketDivisor_pos {A : Finset ℕ} (j : ℕ → ℕ) (hA : ∀ p ∈ A, p.Prime) :
    0 < bucketDivisor A j := prod_pos fun i hi => pow_pos (hA i hi).pos _

lemma bucketDivisor_factorization {A : Finset ℕ} (j : ℕ → ℕ) (hA : ∀ p ∈ A, p.Prime) (p : ℕ) :
    (bucketDivisor A j).factorization p = if p ∈ A then j p else 0 := by
  unfold bucketDivisor
  rw [Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (hA r hr).ne_zero)]
  calc
    _ = ∑ r ∈ A, if r = p then j r else 0 := by
      apply sum_congr rfl
      intro r hr
      rw [(hA r hr).factorization_pow]
      by_cases h : r = p <;> simp [h]
    _ = _ := by simp

end ErdosSuranyi708
