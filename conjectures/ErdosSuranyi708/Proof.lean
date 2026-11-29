module

public import conjectures.ErdosSuranyi708.Pointwise.Exact
import Mathlib.Tactic.Linarith

/-!
The argument is read in this order.

1. `Pointwise/Matching.lean` fixes anchors and at most one repair for each matched input.
2. `Pointwise/Payment.lean` turns the repairs and the remaining primes into a budget of `2n + 1/2`.
3. `Pointwise/Envelope.lean`, with `FairMean.lean` and `ValuationPairs.lean`, compares the
   translated interval with `1, …, M`.
4. `Pointwise/Sieve.lean` moves each weighted count from the initial segment to every interval.
   Below length `9216` the last cofactor step is one 2-adic inequality, in
   `Pointwise/ShortEndpoint.lean`. Longer intervals are in `Pointwise/MiddleEndpoint.lean`
   and `Pointwise/LargeEndpoint.lean`.
5. `Pointwise/Rounding.lean` rounds the fractional selection. The resulting integer is at most `2n`.
-/

namespace ErdosSuranyi708
open Finset

/-- At most two selections per input suffice for every nonempty set of integers at least 2. -/
public theorem pointwise_resolution : PointwiseConjecture :=
  PointwiseCharge.signed_of_envelope exact_envelope (by decide : 0 < 2)

/-- The same bound holds when 1 is an allowed input, as in the 1959 formulation. -/
public theorem pointwise_positive : PointwiseIntervalBound 1 :=
  PointwiseCharge.signed_of_envelope exact_envelope (by decide : 0 < 1)

private theorem interval_of_pointwise {lower : ℕ} (h : PointwiseIntervalBound lower) :
    IntegerIntervalBound lower := by
  intro ε hε
  refine ⟨1, ?_⟩
  intro A hA _hN hmin x
  obtain ⟨B, hB, hcard, hdiv⟩ := h A hA hmin x
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have hle : (B.card : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hcard
  exact ⟨B, hB, by nlinarith [hle, mul_pos hε hpos], hdiv⟩

public theorem resolution : Conjecture := interval_of_pointwise pointwise_resolution

public theorem positive_inputs : IntegerIntervalBound 1 := interval_of_pointwise pointwise_positive

/-- The 1992 strict form on nonnegative shifts follows from the exact bound. -/
public theorem erdos_1992 : Erdos1992 := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro A hA _hn hp x
  obtain ⟨B, hB, hcard, hdiv⟩ := pointwise_resolution A hA hp x
  obtain ⟨S, hS, hScard, hcov⟩ := nat_of_nonneg_selection (M := A.max' hA) hB hdiv
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have hle : (S.card : ℝ) ≤ 2 * (A.card : ℝ) := by simpa [hScard] using (show (B.card : ℝ) ≤ 2 * (A.card : ℝ) by exact_mod_cast hcard)
  exact ⟨S, hS, by nlinarith [hle, mul_pos hε hpos], hcov⟩

end ErdosSuranyi708
