module

public import conjectures.ErdosSuranyi708.Pointwise.Payment
public import conjectures.ErdosSuranyi708.Selection
public import conjectures.ErdosSuranyi708.Statement
public import conjectures.ErdosSuranyi708.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! Rounding the fractional selection down to an integer of size at most 2n. -/

@[expose] public section

namespace ErdosSuranyi708.PointwiseCharge
open Finset

private lemma demand_score (A H : Finset ℕ) (u : H → ℝ) (w : ℕ → ℝ)
    (hu : ∀ p : H, u p = w p) :
    ∑ p : H, u p * ∑ a ∈ A, (a.factorization p.val : ℝ) = ∑ a ∈ A, valuationScore H w a := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [valuationScore, ← sum_coe_sort H (fun p : ℕ ↦ w p * (a.factorization p : ℝ))]
  simp only [hu]

/-- Paying for the remaining prime rows gives an integral selection.
The small positive margin recovers the original integer demands. -/
theorem residual_selection {A H U : Finset ℕ} {x M : ℕ}
    (ha : A ⊆ window 0 M) (hU : U ⊆ window x M)
    (hp : ∀ p ∈ H, p.Prime)
    (hu : ∀ p ∈ A.biUnion Nat.primeFactors, p ∉ H →
      (∑ a ∈ A, a.factorization p) ≤ ∑ b ∈ U, b.factorization p)
    (hd : ∀ w : ℕ → ℝ, (∀ p ∈ H, 0 ≤ w p ∧ w p ≤ 1) →
      (∑ a ∈ A, valuationScore H w a) - (∑ b ∈ window x M, max (valuationScore H w b - 1) 0) +
        (∑ b ∈ U, lost (valuationScore H w b)) + (∑ p ∈ H, (1 - w p)) ≤ 2 * A.card + 1/2) :
    ∃ B ⊆ window x M, Covers A B ∧ B.card ≤ 2 * A.card := by
  classical
  let J := window x M \ U
  let v (p : H) (b : J) := b.val.factorization p.val
  let δ : ℝ := 1 / (4 * ((H.card : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδcap : δ * ((H.card : ℝ) + 1) = 1/4 := by
    dsimp [δ]
    field_simp
  have hδsmall : δ ≤ 1 := by
    have h := mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) H.card)
    linarith
  let d (p : H) : ℝ := (∑ a ∈ A, (a.factorization p.val : ℝ)) -
    (∑ b ∈ U, (b.factorization p.val : ℝ)) - 1 + δ
  let C : ℝ := 2 * A.card + 3/4 - U.card - H.card
  have hcap (p : H) : d p ≤ ∑ b, (v p b : ℝ) := by
    have h := valuation_transport (x := x) ha (hp p p.property) (fun k ↦ (k : ℝ))
      (fun _ _ he ↦ Nat.cast_le.mpr he) Nat.cast_nonneg
    have hs := sum_sdiff hU (f := fun b : ℕ ↦ (b.factorization p.val : ℝ))
    rw [sum_coe_sort J (fun b : ℕ ↦ (b.factorization p.val : ℝ))]
    dsimp only [d]
    linarith
  obtain ⟨S,hs,hrows⟩ := select_of_dual v d C hcap (by
    intro u hwu
    let w (p : ℕ) : ℝ := if h : p ∈ H then u ⟨p,h⟩ else 0
    have uw (p : H) : u p = w p := by simp [w, p.property]
    have hw (p : ℕ) (h : p ∈ H) : 0 ≤ w p ∧ w p ≤ 1 := by
      simpa only [w, dite_eq_left h] using hwu ⟨p,h⟩
    have h := hd w hw
    have e (b : ℕ) : (∑ p : H, u p * (b.factorization p.val : ℝ)) = valuationScore H w b := by
      rw [valuationScore, ← sum_coe_sort H (fun p : ℕ ↦ w p * (b.factorization p : ℝ))]
      simp only [uw]
    have heps : (∑ p : H, u p) * δ ≤ 1/4 := by
      have hle : (∑ p : H, u p) ≤ (H.card : ℝ) := by
        simpa using sum_le_sum (s := univ) (fun (p : H) _ ↦ (hwu p).2)
      linarith [mul_le_mul_of_nonneg_right hle hδ.le]
    have huc : (∑ p ∈ H, (1-w p)) = (H.card : ℝ) - ∑ p : H, u p := by
      rw [sum_sub_distrib, ← sum_coe_sort H w]
      simp [uw]
    have hcomp (z : ℝ) : max (z-1) 0 + 1-z = lost z := by
      unfold lost
      rcases le_total z 1 with hz|hz
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hUe := sum_congr (s₁ := U) rfl (fun b _ ↦ hcomp (valuationScore H w b))
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hUe
    have hj := sum_sdiff hU (f := fun b : ℕ ↦ max (valuationScore H w b - 1) 0)
    simp only [d, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      demand_score _ _ u w uw, v, e]
    rw [sum_coe_sort J (fun b : ℕ ↦ max (valuationScore H w b - 1) 0)]
    dsimp only [C,J]
    linarith)
  let B := S.map (Function.Embedding.subtype fun b ↦ b ∈ J)
  have hb : B ⊆ J := by
    intro b h
    obtain ⟨j, _, rfl⟩ := mem_map.mp h
    exact j.property
  have hdis : Disjoint B U := disjoint_left.mpr (fun _ h ↦ (mem_sdiff.mp (hb h)).2)
  have hB : B ∪ U ⊆ window x M := union_subset (hb.trans sdiff_subset) hU
  refine ⟨B ∪ U, hB, ?_, ?_⟩
  · have hA0 (a : ℕ) (h : a ∈ A) : a ≠ 0 := (mem_Ioc.mp (ha h)).1.ne'
    have hB0 (b : ℕ) (h : b ∈ B ∪ U) : b ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp (hB h)).1).ne'
    apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hA0) (prod_ne_zero_iff.mpr hB0)).mp
    intro p
    rw [Nat.factorization_prod_apply hA0, Nat.factorization_prod_apply hB0]
    by_cases h : p ∈ H
    · have hr := hrows ⟨p,h⟩
      have hr' : ((∑ a ∈ A, a.factorization p : ℕ) : ℝ) <
          (∑ b ∈ B ∪ U, (b.factorization p : ℝ)) + 1 := by
        rw [sum_union hdis]
        simp only [B, sum_map, Function.Embedding.subtype_apply, Nat.cast_sum]
        dsimp only [d,v] at hr
        linarith
      have hn : (∑ a ∈ A, a.factorization p) < (∑ b ∈ B ∪ U, b.factorization p) + 1 := by
        exact_mod_cast hr'
      omega
    · by_cases hP : p ∈ A.biUnion Nat.primeFactors
      · exact (hu p hP h).trans (sum_le_sum_of_subset (subset_union_right (s₁ := B) (s₂ := U)))
      · have hz (a : ℕ) (hh : a ∈ A) : a.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp fun hf ↦ hP (mem_biUnion.mpr ⟨a, hh, hf⟩)
        rw [sum_eq_zero hz]; exact Nat.zero_le _
  · have hcost : (B.card : ℝ) ≤ C + H.card := by simpa [B] using hs
    have hn : (B.card + U.card) < 2 * A.card + 1 := by
      have hh : (B.card : ℝ) + U.card < 2*(A.card : ℝ) + 1 := by dsimp [C] at hcost; linarith
      exact_mod_cast hh
    rw [card_union_of_disjoint hdis]
    omega

end ErdosSuranyi708.PointwiseCharge

namespace ErdosSuranyi708.PointwiseCharge
open Finset

/-- The exact estimate for the capped prime-valuation score on a translated interval. -/
def CappedEnvelope : Prop :=
  ∀ (H : Finset ℕ) (w : ℕ → ℝ) (x M : ℕ), (∀ p ∈ H, p.Prime) →
    (∀ p ∈ H, 0 ≤ w p ∧ w p ≤ 1) →
    (∑ a ∈ window 0 M, max (cappedScore H w a-2) 0) +
      (1/2) * ∑ b ∈ window x M, bonus (cappedScore H w b) ≤
    ∑ b ∈ window x M, max (cappedScore H w b - 1) 0

theorem positive_of_envelope (env : CappedEnvelope) {A : Finset ℕ} {x M : ℕ}
    (ha : A ⊆ window 0 M) : ∃ B ⊆ window x M, Covers A B ∧ B.card ≤ 2 * A.card := by
  classical
  have hA (a : ℕ) (h : a ∈ A) : 0 < a ∧ a ≤ M := by simpa [window] using ha h
  obtain ⟨D⟩ := IntegralMatching.exists_data A x M hA
  let H := A.biUnion Nat.primeFactors \ D.unpriced
  let U := D.rows.image D.anchor ∪ D.repairs
  have hu : U ⊆ window x M := union_subset (by
    rintro b hb
    obtain ⟨a,h,rfl⟩ := mem_image.mp hb
    exact D.anchor_mem a h) D.repairs_sub
  have hp (p : ℕ) (h : p ∈ H) : p.Prime := by
    obtain ⟨a, _, h'⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
    exact Nat.prime_of_mem_primeFactors h'
  apply residual_selection (H := H) ha hu hp (fun p h hn ↦ D.cover p (by
    by_contra hc
    exact hn (mem_sdiff.mpr ⟨h,hc⟩)))
  intro w hw
  have pay := payment D hA w hw
  have transfer := cap_transfer (x := x) ha hp w (fun p h ↦ (hw p h).1)
  have analytic := env H w x M hp hw
  let Z := cappedScore H w
  have hin : (∑ a ∈ A, max (Z a-2) 0) ≤ ∑ a ∈ window 0 M, max (Z a-2) 0 :=
    sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ ↦ le_max_right _ _)
  have heq (z : ℝ) : z + slack z = 2 + max (z-2) 0 := by
    unfold slack
    rcases le_total z 2 with h|h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hsum := sum_congr (s₁ := A) rfl (fun a _ ↦ heq (Z a))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  change (∑ b ∈ U, lost (valuationScore H w b)) + _ ≤
    (∑ a ∈ A, slack (Z a)) + 1/2 + (1/2) * ∑ b ∈ window x M, bonus (Z b) at pay
  dsimp only [Z] at *
  linarith

theorem signed_of_envelope (env : CappedEnvelope) {lower : ℕ} (hl : 0 < lower) :
    PointwiseIntervalBound lower := by
  intro A hA hmin x
  have hC : (1 : ℝ) ≤ 2 * (A.card : ℝ) := by
    have hh : (1 : ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr hA
    linarith
  obtain ⟨B,hb,hcard,hdvd⟩ := lift_signed (x := x) hC (fun y ↦ by
    have hsub : A ⊆ window 0 (A.max' hA) := by
      intro a ha
      exact mem_Ioc.mpr ⟨by have := hmin a ha; omega, by simpa using le_max' A a ha⟩
    obtain ⟨S,hs,hc,hbound⟩ := positive_of_envelope (x := y) env hsub
    exact ⟨S,hs,hc,by exact_mod_cast hbound⟩)
  exact ⟨B,hb,by exact_mod_cast hcard,hdvd⟩

end ErdosSuranyi708.PointwiseCharge
