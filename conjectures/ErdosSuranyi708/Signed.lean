module

public import conjectures.ErdosSuranyi708.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset


/-! Passage between a natural interval and an arbitrary integer interval. -/

@[expose] public section

namespace ErdosSuranyi708
open Finset

/-- Extend a selection bound from positive intervals to every integer interval.
An interval containing zero is covered by selecting zero. A wholly negative
interval is the reflection of a positive one. -/
theorem lift_signed {A : Finset ℕ} {x : ℤ} {M : ℕ} {C : ℝ}
    (hc : 1 ≤ C)
    (h : ∀ y : ℕ, ∃ S ⊆ window y M, Covers A S ∧ (S.card : ℝ) ≤ C) :
    ∃ B ⊆ Ioc x (x + (M : ℤ)),
      (B.card : ℝ) ≤ C ∧ (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b := by
  classical
  by_cases hx : 0 ≤ x
  · obtain ⟨S, hS, hy, hcard⟩ := h x.toNat
    let f : ℕ ↪ ℤ := ⟨Nat.cast, Int.ofNat_injective⟩
    refine ⟨S.map f, ?_, by simpa using hcard, ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
      obtain ⟨h1, h2⟩ := mem_Ioc.mp (hS ha)
      apply mem_Ioc.mpr
      change x < (a : ℤ) ∧ (a : ℤ) ≤ x + M
      omega
    · change (∏ a ∈ A, a) ∣ (∏ b ∈ S, b) at hy
      have hh := Int.natCast_dvd_natCast.mpr hy
      simpa [f, Nat.cast_prod] using hh
  by_cases hz : 0 ≤ x + M
  · exact ⟨{0}, singleton_subset_iff.mpr (mem_Ioc.mpr ⟨by omega, hz⟩), by simpa using hc, by simp⟩
  let y := (-(x + M) - 1).toNat
  obtain ⟨S, hS, hy, hcard⟩ := h y
  let f : ℕ ↪ ℤ := ⟨fun a ↦ -(a : ℤ), fun a b hh ↦ Int.ofNat_injective (neg_injective hh)⟩
  refine ⟨S.map f, ?_, by simpa using hcard, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
    obtain ⟨h1, h2⟩ := mem_Ioc.mp (hS ha)
    apply mem_Ioc.mpr
    change x < -(a : ℤ) ∧ -(a : ℤ) ≤ x + M
    dsimp [y] at h1 h2
    omega
  · rw [prod_map]
    change (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ S, -(b : ℤ)
    rw [prod_neg]
    apply dvd_mul_of_dvd_right
    change (∏ a ∈ A, a) ∣ (∏ b ∈ S, b) at hy
    simpa [Nat.cast_prod] using Int.natCast_dvd_natCast.mpr hy

/-- A nonnegative integer selection is a natural selection of the same size and product. -/
theorem nat_of_nonneg_selection {A : Finset ℕ} {x M : ℕ} {B : Finset ℤ}
    (hB : B ⊆ Ioc (x : ℤ) (x + (M : ℤ)))
    (hdiv : (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b) :
    ∃ S ⊆ window x M, S.card = B.card ∧ Covers A S := by
  classical
  have hs (z : ℤ) (hz : z ∈ B) : 0 ≤ z := by
    have := (mem_Ioc.mp (hB hz)).1
    omega
  have hinj : Set.InjOn Int.toNat (B : Set ℤ) := by
    intro z hz w hw he
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) he
    simpa [Int.toNat_of_nonneg (hs z hz), Int.toNat_of_nonneg (hs w hw)] using hcast
  refine ⟨B.image Int.toNat, ?_, card_image_iff.mpr hinj, ?_⟩
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    obtain ⟨hl, hr⟩ := mem_Ioc.mp (hB hz)
    have hzn : ((Int.toNat z : ℕ) : ℤ) = z := Int.toNat_of_nonneg (hs z hz)
    simp only [window, mem_Ioc] at hl hr ⊢
    omega
  · have himg : (∏ t ∈ B.image Int.toNat, (t : ℤ)) = ∏ z ∈ B, (Int.toNat z : ℤ) :=
      prod_image (f := fun t : ℕ => (t : ℤ)) (g := Int.toNat) hinj
    have hnn : (∏ z ∈ B, (Int.toNat z : ℤ)) = ∏ z ∈ B, z :=
      prod_congr rfl fun z hz => Int.toNat_of_nonneg (hs z hz)
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_prod, Nat.cast_prod, himg, hnn]
    exact hdiv

end ErdosSuranyi708
