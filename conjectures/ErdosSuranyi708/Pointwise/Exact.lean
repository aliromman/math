module

public import conjectures.ErdosSuranyi708.Pointwise.Endpoint
public import conjectures.ErdosSuranyi708.Pointwise.Envelope
public import conjectures.ErdosSuranyi708.Pointwise.MiddleEndpoint
public import conjectures.ErdosSuranyi708.Pointwise.MediumSamples
public import conjectures.ErdosSuranyi708.Pointwise.PrimeMoment
public import conjectures.ErdosSuranyi708.Pointwise.Rounding
public import conjectures.ErdosSuranyi708.Pointwise.SmallEndpoint
import Mathlib.Tactic.Linarith

namespace ErdosSuranyi708

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem medium_check : GeometricSieve.Medium.band GeometricSieve.Medium.samples
    9216 160 2000 := by decide +kernel

private theorem finite_bounds {L y : ℕ} (hL : L < 9216) (hp : y.Prime) (hy : y ≤ L)
    (h₃ : L < 3*y) : GeometricSieve.TerminalBounds L y := by
  by_cases h : L < 2000
  · exact GeometricSieve.small_terminal h hp hy h₃
  · exact GeometricSieve.Medium.band_sound _ GeometricSieve.Medium.samples_valid
      medium_check (by omega) hL hy h₃

private theorem geometric_transfer : ValuationEnvelope.GeometricTransfer :=
  GeometricSieve.nonsmooth_le_of_lastCase (GeometricSieve.last_of_finite_and_large finite_bounds
    (fun S y x L hS hp hy h₃ hl ↦ by
      by_cases h : L < 9000000
      · exact GeometricSieve.middle_window S y x L hS hp hy h₃ hl h
      · exact GeometricSieve.large_window GeometricSieve.prime_recip_sum_le S y x L hS hp hy h₃
          (by omega)))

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
