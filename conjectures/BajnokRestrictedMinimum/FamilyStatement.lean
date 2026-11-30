module

public import conjectures.BajnokRestrictedMinimum.Layers

@[expose] public section
namespace BajnokRestrictedMinimum

/-- A cap in a subgroup of order 2s, followed by lifting through r full cosets of order 2sb.
The last equivalence tests every divisor of the ambient order. -/
def HalfSetFamily : Prop :=
  ∀ s b r q : ℕ, 0<s → 2∣s → (∃ d, 3≤d ∧ Odd d ∧ d∣s) → 0<b → 0<r → 2*r<q →
    let h := 2*s*b
    let k := 2*r*b+1
    let t := k*s
    let n := h*q
    ∃ A : Finset (ZMod n), A.card=t+1 ∧
      (BajnokRestrictedInverse.restricted 2 A).card=2*t-2 ∧
      ((BajnokRestrictedInverse.restricted 2 A).card < prediction n (t+1) ↔
        ¬k∣q ∧ ∀ d, d∣n → 2*(t%d)≤d+1)

/-- An input has the parameters of a lifted half set, and its sum count beats the prediction. -/
def WinningLift (n t : ℕ) : Prop :=
  (∃ s b r q : ℕ, 0<s ∧ 2∣s ∧ (∃ d, 3≤d ∧ Odd d ∧ d∣s) ∧ 0<b ∧ 0<r ∧ 2*r<q ∧
    n=2*s*b*q ∧ t=(2*r*b+1)*s) ∧ 2*t-2 < prediction n (t+1)

/-- A test on the two input integers alone. -/
def pairCriterion (n t : ℕ) : Prop :=
  ∃ N, n=2*N ∧
    let g := t.gcd N
    2∣g ∧ (∃ d, 3≤d ∧ Odd d ∧ d∣g) ∧ Odd (t/g) ∧ 3≤t/g ∧
      ∀ d, d∣n → 2*(t%d)≤d+1

def LiftClassification : Prop :=
  ∀ n t : ℕ, t<n → (WinningLift n t ↔ pairCriterion n t)

/-- Use any half-plus-one subset of the inner subgroup in the last coset. -/
def HasWinningHalfCap (n t : ℕ) : Prop :=
  ∃ (l b r q : ℕ) (hh : 3≤l*b) (C : Finset (ZMod l)),
    0<r ∧ 2*r<q ∧ n=l*b*q ∧ t=r*(l*b)+l/2 ∧ C.card=l/2+1 ∧
    (BajnokRestrictedInverse.restricted 2
      (@stack (l*b) ⟨(lt_of_lt_of_le (by decide : 0<3) hh).ne'⟩ q r (layer b 0 C))).card <
      prediction n (t+1)

/-- The arithmetic test is necessary and sufficient for the entire geometric family. -/
def HalfCapClassification : Prop :=
  ∀ n t : ℕ, t<n → (HasWinningHalfCap n t ↔ pairCriterion n t)

end BajnokRestrictedMinimum
