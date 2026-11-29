module

public import conjectures.ErdosSuranyi708.Scores
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import conjectures.ErdosSuranyi708.Pointwise.Matching
import Mathlib.Tactic.Linarith


/-! Turning anchors and repairs into a budget of 2n + 1/2. -/

@[expose] public section

namespace ErdosSuranyi708.PointwiseCharge
open Finset

def lost (x : ℝ) : ℝ := max (1-x) 0
def slack (x : ℝ) : ℝ := max (2-x) 0
def bonus (x : ℝ) : ℝ := min 1 (max (x-1) 0)

private def code (p : ℕ) (i : Bool) : ℕ :=
  if p = 2 then (if i then 1 else 0) else if i then p else p-1

private lemma code_le (p : ℕ) (i : Bool) : code p i ≤ p := by
  by_cases h : p = 2 <;> cases i <;> simp [code,h]

private lemma code_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i j : Bool}
    (he : code p i = code q j) : p = q ∧ i = j := by
  by_cases hp' : p = 2 <;> by_cases hq' : q = 2
  · subst p; subst q
    cases i <;> cases j <;> simp_all [code]
  · obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq'
    have := hq.two_le
    cases i <;> cases j <;> simp_all [code]
    omega
  · obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp'
    have := hp.two_le
    cases i <;> cases j <;> simp_all [code]
  · obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp'
    obtain ⟨l,hl⟩ := hq.odd_of_ne_two hq'
    have := hq.two_le
    have := hp.two_le
    cases i <;> cases j <;> simp_all [code] <;> omega

/-- Two representatives per distinct prime suffice after adding one extra point. -/
theorem coupons {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (I : Finset ℕ) (hzero : 0 ∉ I)
    (L : ι → Finset ℕ) (hL : ∀ i, L i ⊆ I) (hc : ∀ i, p i ≤ (L i).card)
    (c : ι → ℝ) (t : ℕ → ℝ) (hc1 : ∀ i, c i ≤ 1)
    (ht : ∀ b ∈ I, 0 ≤ t b) (hpay : ∀ i b, b ∈ L i → c i ≤ t b) :
    2 * ∑ i, c i ≤ 1 + ∑ b ∈ I, t b := by
  classical
  let labels (j : ι × Bool) := insert 0 (L j.1)
  let fcode (j : ι × Bool) := code (p j.1) j.2
  have hcode : Function.Injective fcode := by
    intro i j he
    obtain ⟨h₁,h₂⟩ := code_inj (hp i.1) (hp j.1) he
    exact Prod.ext (hinj h₁) h₂
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' labels).mp (by
    intro S
    by_cases hS : S.Nonempty
    · obtain ⟨m,hm,hmax⟩ := S.exists_max_image (fun j : ι × Bool ↦ p j.1) hS
      have hle : S.image fcode ⊆ range (p m.1+1) := by
        intro n hn
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (Nat.lt_succ_of_le ((code_le ..).trans (hmax j hj)))
      have hn : 0 ∉ L m.1 := fun he ↦ hzero (hL _ he)
      calc
        S.card = (S.image fcode).card := (card_image_of_injective _ hcode).symm
        _ ≤ (range (p m.1+1)).card := card_le_card hle
        _ ≤ (labels m).card := by simpa [labels, hn] using hc m.1
        _ ≤ (S.biUnion labels).card := card_le_card (subset_biUnion_of_mem labels hm)
    · simp [not_nonempty_iff_eq_empty.mp hS])
  let v (b : ℕ) := if b = 0 then (1:ℝ) else t b
  have hpt (j : ι × Bool) : c j.1 ≤ v (f j) := by
    rcases mem_insert.mp (hmem j) with he | he
    · simpa [v, he] using hc1 j.1
    · have hn : f j ≠ 0 := fun eq ↦ hzero (eq ▸ hL _ he)
      simpa [v, hn] using hpay j.1 (f j) he
  have hsub : univ.image f ⊆ insert 0 I := by
    intro b hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact insert_subset_insert 0 (hL _) (hmem j)
  calc
    2 * ∑ i, c i = ∑ j : ι × Bool, c j.1 := by
      simp [Fintype.sum_prod_type, two_mul, sum_add_distrib]
    _ ≤ ∑ j : ι × Bool, v (f j) := sum_le_sum fun j _ ↦ hpt j
    _ = ∑ b ∈ univ.image f, v b := by rw [sum_image hf.injOn]
    _ ≤ ∑ b ∈ insert 0 I, v b := sum_le_sum_of_subset_of_nonneg hsub (by
      intro b hb _
      rcases mem_insert.mp hb with hb|hb
      · simp [v, hb]
      · simpa [v, show b ≠ 0 from fun e ↦ hzero (e ▸ hb)] using ht b hb)
    _ = 1 + ∑ b ∈ I, t b := by
      rw [sum_insert hzero]
      simp only [v, ite_eq_left rfl]
      congr 1
      exact sum_congr rfl fun b hb ↦ ite_eq_right (fun (e : b = 0) ↦ hzero (e ▸ hb))

theorem capped_mono_dvd {H : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ p ∈ H, 0 ≤ w p)
    {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) : cappedScore H w a ≤ cappedScore H w b := by
  apply sum_le_sum
  intro p hp
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (by exact_mod_cast ((Nat.factorization_le_iff_dvd (show a ≠ 0 by rintro rfl; simp_all) hb).mpr hd p))
    (hw p hp))

theorem capped_le_val {H : Finset ℕ} {w : ℕ → ℝ} (a : ℕ) :
    cappedScore H w a ≤ valuationScore H w a := by
  exact sum_le_sum fun _ _ ↦ min_le_right _ _

theorem capped_remove {H : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ p ∈ H, 0 ≤ w p)
    {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) (hd : p ∣ a) :
    cappedScore H w a ≤ cappedScore H w (a/p) + (if p ∈ H then w p else 0) := by
  obtain ⟨j,rfl⟩ := hd
  have hj : j ≠ 0 := by aesop
  rw [Nat.mul_div_cancel_left _ hp.pos]
  have hpoint (r : ℕ) (hr : r ∈ H) :
      min 1 (w r * ((p*j).factorization r : ℝ)) ≤
      min 1 (w r * (j.factorization r : ℝ)) + (if r = p then w r else 0) := by
    rw [Nat.factorization_mul hp.ne_zero hj, Finsupp.add_apply, Nat.cast_add,
      hp.factorization]
    by_cases he : r = p
    · subst r
      simp only [Finsupp.single_eq_same, Nat.cast_one, ite_true, mul_add, mul_one]
      by_cases h : w p * (j.factorization p : ℝ) ≤ 1
      · rw [min_eq_right h]
        exact (min_le_right ..).trans (by linarith)
      · rw [min_eq_left (le_of_not_ge h)]
        exact (min_le_left ..).trans (by linarith [hw p hr])
    · simp [he]
  have h := sum_le_sum hpoint
  simpa [cappedScore, sum_add_distrib] using h

theorem witness_bound (s v w : ℝ) (hsv : s ≤ v+w) (hw : 0 ≤ w) :
    1-w ≤ slack s + bonus v := by
  unfold slack bonus
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem anchor_bound (z : ℝ) : 1+lost z ≤ slack z + bonus z := by
  unfold lost slack bonus
  simp only [max_def, min_def]
  split_ifs <;> linarith

end ErdosSuranyi708.PointwiseCharge

namespace ErdosSuranyi708.PointwiseCharge
open Finset

private theorem bonus_mono : Monotone bonus := fun _ _ h ↦
  min_le_min le_rfl (max_le_max (sub_le_sub_right h 1) le_rfl)

private theorem lost_anti : Antitone lost := fun _ _ h ↦
  max_le_max (sub_le_sub_left h 1) le_rfl

private theorem fixed_cost {A : Finset ℕ} {x M : ℕ} (D : IntegralMatching.Data A x M)
    (V : ℕ → ℝ) (hV : ∀ b, 0 ≤ V b) :
    (∑ b ∈ D.rows.image D.anchor ∪ D.repairs, lost (V b)) ≤
      ∑ a ∈ D.rows, (1 + lost (V (D.anchor a))) := by
  classical
  have hcap : (∑ b ∈ D.repairs, lost (V b)) ≤ (D.repairs.card : ℝ) := by
    calc
      (∑ b ∈ D.repairs, lost (V b)) ≤ ∑ _b ∈ D.repairs, (1:ℝ) := by
        apply sum_le_sum
        intro b _
        exact max_le (sub_le_self _ (hV b)) zero_le_one
      _ = _ := by simp
  have hi : 0 ≤ ∑ b ∈ D.rows.image D.anchor ∩ D.repairs, lost (V b) :=
    sum_nonneg fun _ _ ↦ le_max_right ..
  have hu := sum_union_inter (s₁ := D.rows.image D.anchor) (s₂ := D.repairs)
    (f := fun b ↦ lost (V b))
  rw [sum_image D.anchor_inj] at hu
  rw [sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  have hcard : (D.repairs.card : ℝ) ≤ D.rows.card := by exact_mod_cast D.repairs_card
  linarith

theorem payment {A : Finset ℕ} {x M : ℕ} (D : IntegralMatching.Data A x M)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (w : ℕ → ℝ)
    (hw : ∀ p ∈ A.biUnion Nat.primeFactors \ D.unpriced, 0 ≤ w p ∧ w p ≤ 1) :
    (∑ b ∈ D.rows.image D.anchor ∪ D.repairs,
      lost (valuationScore (A.biUnion Nat.primeFactors \ D.unpriced) w b)) +
    (∑ p ∈ A.biUnion Nat.primeFactors \ D.unpriced, (1-w p)) ≤
    (∑ a ∈ A, slack (cappedScore (A.biUnion Nat.primeFactors \ D.unpriced) w a)) + 1/2 +
      (1/2) * ∑ b ∈ window x M, bonus (cappedScore (A.biUnion Nat.primeFactors \ D.unpriced) w b) := by
  classical
  let H := A.biUnion Nat.primeFactors \ D.unpriced
  let Z := cappedScore H w
  let V := valuationScore H w
  let J := D.rows ⊕ H
  let row : J → ℕ := Sum.elim Subtype.val (fun p ↦ D.owner p.val)
  let key : J → ℕ := Sum.elim (fun a ↦ D.defer a.val) Subtype.val
  let cost : J → ℝ := Sum.elim (fun a ↦ 1+lost (V (D.anchor a.val))) (fun p ↦ 1-w p.val)
  let co (j : J) := row j / key j
  let L (j : J) := (window x M).filter (co j ∣ ·)
  have hn (p : ℕ) (hp : p ∈ H) : 0 ≤ w p := (hw p hp).1
  have hrow (j : J) : row j ∈ A := by
    cases j with
    | inl a => exact D.rows_sub a.property
    | inr p => exact (mem_sdiff.mp (D.owner_mem _ p.property).1).1
  have hkey (j : J) : key j ∈ (row j).primeFactors := by
    cases j with
    | inl a => exact (D.defer_mem _ a.property).2
    | inr p => exact (D.owner_mem _ p.property).2
  have hkeyInj : Function.Injective key := by
    intro i j he
    cases i with
    | inl a =>
      cases j with
      | inl b => exact congrArg Sum.inl (Subtype.ext (D.defer_inj a.property b.property he))
      | inr p =>
        change D.defer a.val = p.val at he
        exact False.elim ((mem_sdiff.mp p.property).2
          (he ▸ (D.defer_mem _ a.property).1 : p.val ∈ D.unpriced))
    | inr p =>
      cases j with
      | inl a =>
        change p.val = D.defer a.val at he
        exact False.elim ((mem_sdiff.mp p.property).2
          (he.symm ▸ (D.defer_mem _ a.property).1 : p.val ∈ D.unpriced))
      | inr q => exact congrArg Sum.inr (Subtype.ext he)
  have hrowInj : Function.Injective row := by
    intro i j he
    cases i with
    | inl a =>
      cases j with
      | inl b => exact congrArg Sum.inl (Subtype.ext he)
      | inr p =>
        change a.val = D.owner p.val at he
        exact False.elim ((mem_sdiff.mp (D.owner_mem _ p.property).1).2
          (he ▸ a.property : D.owner p.val ∈ D.rows))
    | inr p =>
      cases j with
      | inl a =>
        change D.owner p.val = a.val at he
        exact False.elim ((mem_sdiff.mp (D.owner_mem _ p.property).1).2
          (he.symm ▸ a.property : D.owner p.val ∈ D.rows))
      | inr q => exact congrArg Sum.inr (Subtype.ext (D.owner_inj p.property q.property he))
  have hcapacity (j : J) : key j ≤ (L j).card := by
    have hp := Nat.prime_of_mem_primeFactors (hkey j)
    have hd := Nat.dvd_of_mem_primeFactors (hkey j)
    obtain ⟨hpos,hle⟩ := ha _ (hrow j)
    have hc : 0 < co j := Nat.div_pos (Nat.le_of_dvd hpos hd) hp.pos
    exact ((Nat.le_div_iff_mul_le hc).2 ((Nat.mul_div_cancel' hd).le.trans hle)).trans
      (window_multiples_lower x M (co j))
  have hpay := coupons key (fun j ↦ Nat.prime_of_mem_primeFactors (hkey j)) hkeyInj
    (window x M) (by intro h; have := (mem_Ioc.mp h).1; omega) L (fun _ ↦ filter_subset ..)
    hcapacity (fun j ↦ bonus (Z (co j))) (fun b ↦ bonus (Z b)) (fun _ ↦ min_le_left ..)
    (fun _ _ ↦ le_min zero_le_one (le_max_right ..)) (fun j b hb ↦ bonus_mono
      (capped_mono_dvd hn (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hb).1).1).ne'
        (mem_filter.mp hb).2))
  have hpoint (j : J) : cost j ≤ slack (Z (row j)) + bonus (Z (co j)) := by
    have hfull := capped_remove hn (ha _ (hrow j)).1.ne'
      (Nat.prime_of_mem_primeFactors (hkey j)) (Nat.dvd_of_mem_primeFactors (hkey j))
    cases j with
    | inl a =>
      have hnot : D.defer a.val ∉ H := fun h ↦ (mem_sdiff.mp h).2 (D.defer_mem _ a.property).1
      have hco : Z a.val ≤ Z (co (.inl a)) := by simpa [Z, co, key, row, hnot] using hfull
      have hva : Z a.val ≤ V (D.anchor a.val) := by
        apply le_trans _ (capped_le_val _)
        apply sum_le_sum
        intro p hp
        have hval := D.anchor_factor (p := p) (ha _ (D.rows_sub a.property)).1.ne'
          a.property (mem_sdiff.mp hp).2
        exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hval) (hn _ hp))
      change 1 + lost (V (D.anchor a)) ≤ slack (Z a) + bonus (Z (co (.inl a)))
      linarith only [lost_anti hva, anchor_bound (Z a), bonus_mono hco]
    | inr p =>
      apply witness_bound _ _ _ _ (hn _ p.property)
      simpa [Z, co, row, key, p.property] using hfull
  have hs : (∑ j : J, slack (Z (row j))) ≤ ∑ a ∈ A, slack (Z a) := by
    rw [← sum_image (s := (univ : Finset J)) (g := row)
      (f := fun a ↦ slack (Z a)) hrowInj.injOn]
    apply sum_le_sum_of_subset_of_nonneg
    · intro a h
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact hrow j
    · exact fun _ _ _ ↦ le_max_right ..
  have hsum := sum_le_sum (s := (univ : Finset J)) (fun j _ ↦ hpoint j)
  rw [sum_add_distrib] at hsum
  have hactual := fixed_cost D V (fun b ↦ sum_nonneg fun p hp ↦
    mul_nonneg (hn p hp) (Nat.cast_nonneg _))
  have hfee : (∑ j : J, cost j) =
      (∑ a ∈ D.rows, (1+lost (V (D.anchor a)))) + ∑ p ∈ H, (1-w p) := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (·+·) (sum_coe_sort D.rows (fun a ↦ 1+lost (V (D.anchor a))))
      (sum_coe_sort H (fun p ↦ 1-w p))
  rw [hfee] at hsum
  change _ + (∑ p ∈ H, (1-w p)) ≤ (∑ a ∈ A, slack (Z a)) + 1/2 +
    (1/2) * ∑ b ∈ window x M, bonus (Z b)
  change (∑ b ∈ D.rows.image D.anchor ∪ D.repairs, lost (V b)) + _ ≤ _
  linarith

end ErdosSuranyi708.PointwiseCharge
