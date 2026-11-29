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
  classical
  obtain ⟨B, hB, hcard, hdiv⟩ := pointwise_resolution A hA hp x
  let M : ℕ := A.max' hA
  have hposb : ∀ b ∈ B, 0 ≤ b := by
    intro b hb
    have hb' := mem_Ioc.mp (hB hb)
    omega
  let S := B.image Int.toNat
  have hinj : Set.InjOn Int.toNat (B : Set ℤ) := by
    intro a ha c hc heq
    have ha0 := hposb a ha
    have hc0 := hposb c hc
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) heq
    simpa [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hc0] using hcast
  have hScard : S.card = B.card := card_image_iff.mpr hinj
  have hS : S ⊆ window x M := by
    intro n hn
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hn
    have hb' := mem_Ioc.mp (hB hb)
    have hbn : ((Int.toNat b : ℕ) : ℤ) = b := Int.toNat_of_nonneg (hposb b hb)
    simp only [window, mem_Ioc] at hb' ⊢
    omega
  have hprod : (∏ s ∈ S, (s : ℤ)) = ∏ b ∈ B, b := by
    have himg : (∏ s ∈ S, (s : ℤ)) = ∏ b ∈ B, (Int.toNat b : ℤ) := by
      simpa [show S = B.image Int.toNat from rfl] using
        (prod_image (f := fun n : ℕ => (n : ℤ)) (g := Int.toNat) hinj)
    refine himg.trans (prod_congr rfl ?_)
    intro b hb
    exact Int.toNat_of_nonneg (hposb b hb)
  have hcov : Covers A S := by
    have hdiv' : (∏ a ∈ A, (a : ℤ)) ∣ ∏ s ∈ S, (s : ℤ) := by simpa [hprod] using hdiv
    exact Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_prod] using hdiv')
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have hle : (S.card : ℝ) ≤ 2 * (A.card : ℝ) := by
    have hnat : S.card ≤ 2 * A.card := by simpa [hScard] using hcard
    exact_mod_cast hnat
  exact ⟨S, hS, by nlinarith [hle, mul_pos hε hpos], hcov⟩

end ErdosSuranyi708
