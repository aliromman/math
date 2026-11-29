module

public import conjectures.ErdosSuranyi708.Pointwise.Envelope
public import conjectures.ErdosSuranyi708.Pointwise.MiddleEndpoint
public import conjectures.ErdosSuranyi708.Pointwise.Rounding
public import conjectures.ErdosSuranyi708.Pointwise.ShortEndpoint
import Mathlib.Tactic.Linarith

/-! The three length regimes, assembled into the capped envelope. -/


namespace ErdosSuranyi708

private theorem geometric_transfer : ValuationEnvelope.GeometricTransfer :=
  GeometricSieve.nonsmooth_le_of_lastCase (fun S y x L hS hp hy h₃ ↦ by
    by_cases hs : L<9216
    · exact GeometricSieve.Short.window hS hp hy h₃ hs
    by_cases hm : L<9000000
    · exact GeometricSieve.middle_window S y x L hS hp hy h₃ (by omega) hm
    · exact GeometricSieve.large_window GeometricSieve.prime_recip_sum_le S y x L hS hp hy h₃
        (by omega))

/-- The interval estimate pays the cost of rounding every remaining prime constraint. -/
public theorem exact_envelope : PointwiseCharge.CappedEnvelope := by
  intro P w x M hp hw
  have h := ValuationEnvelope.sharpened_hinge_of_sieve geometric_transfer P w x M hp
    (fun p hh ↦ (hw p hh).1)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div] at h
  change _ + (1/2) * (∑ b ∈ window x M, min 1 (hinge (cappedScore P w b))) ≤
    ∑ b ∈ window x M, hinge (cappedScore P w b)
  linarith

end ErdosSuranyi708
