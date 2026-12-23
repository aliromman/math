module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Erdős Problem 708

Let A be a set of n distinct integers at least 2, with n positive and M its maximum.
In any M consecutive integers, select a subset B whose product is a multiple of
the product of A. The bound limits the size of B. It does not prescribe its size.
For an interval that contains zero, the singleton set {0} suffices.

Comparator checks the three statements below against the proofs in Proof.lean.
-/

@[expose] public section
namespace ErdosSuranyi708

/-- The M consecutive natural numbers after x. -/
def window (x M : ℕ) : Finset ℕ := Finset.Ioc x (x + M)

/-- The product of the elements of A divides the product of the elements of B. -/
def Covers (A B : Finset ℕ) : Prop := (∏ a ∈ A, a) ∣ ∏ b ∈ B, b

/-- For inputs at least lower, every integer shift admits a selection of at most 2n elements. -/
def PointwiseIntervalBound (lower : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (hA : A.Nonempty), (∀ a ∈ A, lower ≤ a) → ∀ x : ℤ,
    ∃ B ⊆ Finset.Ioc x (x + (A.max' hA : ℤ)), B.card ≤ 2 * A.card ∧
      (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b

/-- The pointwise bound for sets of integers at least 2. -/
def PointwiseConjecture : Prop := PointwiseIntervalBound 2

/-- For each positive ε, the bound (2 + ε)n holds for all n ≥ N and all integer shifts. -/
def IntegerIntervalBound (lower : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (A : Finset ℕ) (hA : A.Nonempty),
    N ≤ A.card → (∀ a ∈ A, lower ≤ a) → ∀ x : ℤ,
      ∃ B ⊆ Finset.Ioc x (x + (A.max' hA : ℤ)),
        (B.card : ℝ) ≤ (2 + ε) * A.card ∧ (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b

/-- The asymptotic bound for sets of integers at least 2. -/
def Conjecture : Prop := IntegerIntervalBound 2

/-- The strict 1992 bound for n > N and nonnegative shifts. -/
def Erdos1992 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (A : Finset ℕ) (hA : A.Nonempty),
    N < A.card → (∀ a ∈ A, 2 ≤ a) → ∀ x : ℕ,
      ∃ B ⊆ window x (A.max' hA), (B.card : ℝ) < (2 + ε) * A.card ∧ Covers A B

-- Only these three Comparator targets omit their proofs.
set_option warn.sorry false

/-- At most 2n distinct factors suffice for every n ≥ 1 and every integer shift. -/
theorem pointwise_resolution : PointwiseConjecture := by sorry

/-- For each positive ε, at most (2 + ε)n factors suffice for all large n and all integer shifts. -/
theorem resolution : Conjecture := by sorry

/-- For each positive ε and all large n, fewer than (2 + ε)n factors suffice for every x ≥ 0. -/
theorem erdos_1992 : Erdos1992 := by sorry

end ErdosSuranyi708
