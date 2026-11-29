module

public import conjectures.ErdosSuranyi708.HistoricalLower
public import conjectures.ErdosSuranyi708.Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The least sufficient number of selections

`g n` is the smallest budget that works for every `n`-element input and every
integer interval. The 1959 construction and the exact upper bound give
`g n = (2 + o(1)) n`. -/

@[expose] public section
namespace ErdosSuranyi708
open Finset Filter

/-- A budget works for every input of size `n` and every integer interval. -/
def Sufficient (n k : ℕ) : Prop := ∀ (A : Finset ℕ) (hA : A.Nonempty), A.card = n →
  (∀ a ∈ A, 2 ≤ a) → ∀ x : ℤ, ∃ B ⊆ Ioc x (x + (A.max' hA : ℤ)),
    B.card ≤ k ∧ (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b

theorem sufficient_two (n : ℕ) : Sufficient n (2 * n) := by
  intro A hA hcard hp x
  obtain ⟨B, hB, hc, hd⟩ := pointwise_resolution A hA hp x
  exact ⟨B, hB, by simpa [hcard] using hc, hd⟩

/-- The least universal selection budget in Erdős Problem 708. -/
noncomputable def g (n : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨2 * n, sufficient_two n⟩ : ∃ k, Sufficient n k)

theorem isLeast_budget (n : ℕ) : IsLeast {k | Sufficient n k} (g n) := by
  classical
  exact ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩

theorem g_le_two (n : ℕ) : g n ≤ 2 * n :=
  (isLeast_budget n).2 (sufficient_two n)

private theorem lower_for_budget {n k : ℕ} (hk : Sufficient n k)
    {A : Finset ℕ} (hA : A.Nonempty) (hn : A.card = n) (ha : ∀ a ∈ A, 2 ≤ a)
    (x : ℕ) : ∃ B ⊆ window x (A.max' hA), Covers A B ∧ B.card ≤ k := by
  obtain ⟨S, hS, hc, hd⟩ := hk A hA hn ha (x : ℤ)
  obtain ⟨T, hT, hcard, hcov⟩ := nat_of_nonneg_selection (M := A.max' hA) hS hd
  exact ⟨T, hT, hcov, by simpa [hcard] using hc⟩

/-- The 1959 examples and the bound of two selections per input give the sharp limit. -/
public theorem asymptotic_ratio :
    Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (nhds 2) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hδ : 0 < min ε 1 := lt_min hε (by norm_num)
  obtain ⟨N, hN⟩ := historical_lower (min ε 1) hδ
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨A, hA, hc, ha, x, hx⟩ := hN n (le_trans (le_max_left _ _) hn)
  obtain ⟨B, hB, hd, hb⟩ := lower_for_budget (isLeast_budget n).1 hA hc ha x
  have hlow : (2 - min ε 1) * (n : ℝ) < B.card := hx B hB hd
  have hble : (B.card : ℝ) ≤ g n := by exact_mod_cast hb
  have hgu : (g n : ℝ) ≤ 2 * n := by exact_mod_cast g_le_two n
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hgt : 2 - min ε 1 < (g n : ℝ) / n := by
      rw [lt_div_iff₀ hnR]
      linarith
    linarith [min_le_left ε (1 : ℝ)]
  · have hle : (g n : ℝ) / n ≤ 2 := by
      rw [div_le_iff₀ hnR]
      linarith
    linarith

end ErdosSuranyi708
