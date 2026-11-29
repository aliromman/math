module

public import conjectures.ErdosSuranyi708.Statement
public import Mathlib.Data.Nat.Factorization.Basic


/-! How many multiples of a fixed integer lie in an interval of a given length. -/

@[expose] public section

namespace ErdosSuranyi708
open Finset

/-- Every interval of `M` positive integers contains at least `⌊M / d⌋` multiples of `d`. -/
theorem window_multiples_lower (x M d : ℕ) :
    M / d ≤ ((window x M).filter (d ∣ ·)).card := by
  have eq : (window x M).filter (d ∣ ·) =
      ((Ioc 0 (x + M)).filter (d ∣ ·)) \ ((Ioc 0 x).filter (d ∣ ·)) := by
    ext n
    simp only [window, mem_filter, mem_Ioc, mem_sdiff]
    omega
  rw [eq, card_sdiff_of_subset, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]
  · have := Nat.div_add_div_le_add_div (x := x) (y := M) (z := d)
    omega
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn ⊢
    omega

end ErdosSuranyi708
