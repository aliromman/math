module

public import conjectures.ErdosSuranyi708.Pointwise.Sieve
public import conjectures.ErdosSuranyi708.Pointwise.Profiles


@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset

/-- The arithmetic bounds on the two survivor profiles suffice for the last cofactor case. -/
theorem last_of_bounds {S : Finset ℕ} {y x L : ℕ} (hS : ∀ q ∈ S, q.Prime ∧ q≤y)
    (hp : y.Prime) (hy : y≤L) (hL : L<3*y) (bounds : TerminalBounds L y) :
    (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  rw [show (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) = _
    from rough_sum S y L hp.two_le hL (fun q hq ↦ (hS q hq).2)]
  exact mass_of_terminalBounds S y x L hS hp.two_le (hp.pos.trans_le hy) bounds

/-- The finite scalar certificate and the analytic large-length bound cover all lengths. -/
theorem last_of_finite_and_large {cutoff : ℕ}
    (finite : ∀ {L y : ℕ}, L<cutoff → y.Prime → y≤L → L<3*y → TerminalBounds L y)
    (large : ∀ (S : Finset ℕ) (y x L : ℕ), (∀q∈S, q.Prime ∧ q≤y) → y.Prime →
      y≤L → L<3*y → cutoff≤L →
        (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L) : LastCase := by
  intro S y x L hS hp hy hL
  by_cases h : L<cutoff
  · exact last_of_bounds hS hp hy hL (finite h hp hy hL)
  · exact large S y x L hS hp hy hL (by omega)

end ErdosSuranyi708.GeometricSieve
