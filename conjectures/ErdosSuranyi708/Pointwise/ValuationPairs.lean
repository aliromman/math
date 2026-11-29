module

public import conjectures.ErdosSuranyi708.Pointwise.FairMean
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Order.Prod.Lex.Basic
public import conjectures.ErdosSuranyi708.SeedArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-! Pairing valuation levels so that each repair is paid for. -/

@[expose] public section

namespace ErdosSuranyi708.ValuationEnvelope
open Finset FairEnvelope

abbrev Label := ℕ ×ₗ ℕ
def base (i : Label) : ℕ := (ofLex i).1
def level (i : Label) : ℕ := (ofLex i).2
def labelsBelow (T : Finset Label) (i : Label) := T.filter (fun j ↦ j < i)
def lowerBases (T : Finset Label) (i : Label) := T.filter (fun j ↦ base j < base i)
def sameBelow (T : Finset Label) (i : Label) := T.filter (fun j ↦ base j = base i ∧ level j < level i)
def context (T : Finset Label) (i j : Label) := labelsBelow T j ∪ sameBelow T i

theorem lex_iff (i j : Label) : i < j ↔
    base i < base j ∨ base i = base j ∧ level i < level j := Prod.Lex.toLex_lt_toLex

theorem below_split (T : Finset Label) (i : Label) :
    labelsBelow T i = lowerBases T i ∪ sameBelow T i := by
  ext j
  simp only [labelsBelow,lowerBases,sameBelow,mem_filter,mem_union,lex_iff]
  tauto

theorem below_disjoint (T : Finset Label) (i : Label) :
    Disjoint (lowerBases T i) (sameBelow T i) := by
  refine disjoint_left.mpr fun j hj h' ↦ ?_
  obtain ⟨_,h⟩ := mem_filter.mp hj
  exact h.ne (mem_filter.mp h').2.1

theorem context_disjoint (T : Finset Label) {i j : Label} (h : base j < base i) :
    Disjoint (labelsBelow T j) (sameBelow T i) := by
  refine disjoint_left.mpr fun k hk h' ↦ ?_
  have hl := (lex_iff k j).mp (mem_filter.mp hk).2
  have hb := (mem_filter.mp h').2.1
  omega

private lemma below_lowerBases (T : Finset Label) {i j : Label} (h : base j < base i) :
    labelsBelow (lowerBases T i) j = labelsBelow T j := by
  ext k
  simp only [labelsBelow,lowerBases,mem_filter]
  refine ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun ⟨ht,hl⟩ ↦ ⟨⟨ht,?_⟩,hl⟩⟩
  have he := (lex_iff k j).mp hl
  omega

private lemma telescoping (T : Finset Label) (w : Label → ℝ) (f : ℝ → ℝ) :
    mean T w f = f 0 + (1/2) * ∑ i ∈ T,
      mean (labelsBelow T i) w (fun x ↦ f (x+w i)-f x) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert p T hp ih =>
    have hn : p ∉ T := fun h ↦ (lt_irrefl p) (hp p h)
    have htop : labelsBelow (insert p T) p = T := by
      ext i
      simp only [labelsBelow,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl | hi,hl⟩
        · exact (lt_irrefl _ hl).elim
        · exact hi
      · intro h
        exact ⟨Or.inr h,hp i h⟩
    have hrest (j) (hj : j ∈ T) : labelsBelow (insert p T) j = labelsBelow T j := by
      ext i
      simp only [labelsBelow,mem_filter,mem_insert]
      have hh := hp j hj
      grind
    rw [mean_insert hn,sum_insert hn,htop,mean_sub]
    have he := sum_congr rfl fun j hj ↦ congrArg
      (fun U ↦ mean U w (fun x ↦ f (x+w j)-f x)) (hrest j hj)
    rw [he]
    linarith

noncomputable def pair (T : Finset Label) (w : Label → ℝ) (i j : Label) : ℝ :=
  (1/2) * mean (context T i j) w (fun x ↦ crossingLength x (w i) (w j))

theorem pair_nonneg (T : Finset Label) (w : Label → ℝ) {i j : Label}
    (hi : 0 ≤ w i) (hj : 0 ≤ w j) : 0 ≤ pair T w i j := by
  unfold pair mean
  exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ crossingLength_nonneg hi hj))

/-- Expand the fair mean into transfers with heads at two distinct prime bases. -/
theorem expand_pairs (T : Finset Label) (w : Label → ℝ)
    (hn : ∀ i ∈ T, 0 ≤ w i)
    (hw : ∀ i ∈ T, (∑ k ∈ T.filter (fun k ↦ base k = base i), w k) ≤ 1) :
    2 * mean T w hinge = ∑ i ∈ T, ∑ j ∈ lowerBases T i, pair T w i j := by
  have zero : hinge 0 = 0 := by norm_num [hinge]
  rw [telescoping,zero,zero_add]
  ring_nf
  refine sum_congr rfl fun i hi ↦ ?_
  change mean (labelsBelow T i) w (fun x ↦ increment x (w i)) = _
  rw [below_split, mean_union _ _ (below_disjoint ..),telescoping]
  have fzero : mean (sameBelow T i) w (fun z ↦ increment (z+0) (w i)) = 0 := by
    unfold mean
    rw [sum_eq_zero, mul_zero]
    intro V hV
    have sub : V ⊆ sameBelow T i := mem_powerset.mp hV
    have hnot : i ∉ V := fun hh ↦ (Nat.lt_irrefl _) (mem_filter.mp (sub hh)).2.2
    have hinc : insert i V ⊆ T.filter (fun k ↦ base k = base i) :=
      insert_subset (mem_filter.mpr ⟨hi,rfl⟩) (fun k hk ↦
        mem_filter.mpr ⟨(mem_filter.mp (sub hk)).1,(mem_filter.mp (sub hk)).2.1⟩)
    have hlo := (sum_le_sum_of_subset_of_nonneg hinc (fun k hk _ ↦ hn k (mem_filter.mp hk).1)).trans
      (hw i hi)
    rw [sum_insert hnot] at hlo
    have hp := hn i hi
    simp [increment,hinge,max_eq_right (by linarith : (∑ k ∈ V, w k) + w i - 1 ≤ 0),
      max_eq_right (by linarith : (∑ k ∈ V, w k) - 1 ≤ 0)]
  rw [fzero,zero_add,mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hbase := (mem_filter.mp hj).2
  rw [below_lowerBases T hbase,pair,context,mean_union _ _ (context_disjoint T hbase)]
  congr 1
  apply congrArg (mean (labelsBelow T j) w)
  funext x
  rw [← mean_sub]
  congr 1
  funext z
  simp only [crossingLength,add_assoc]

def survives (T : Finset Label) (i j : Label) : Prop :=
  ¬ T ⊆ insert i (insert j (context T i j))

instance (T : Finset Label) (i j : Label) : Decidable (survives T i j) :=
  inferInstanceAs (Decidable (¬ T ⊆ insert i (insert j (context T i j))))

noncomputable def retained (T : Finset Label) (w : Label → ℝ) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ lowerBases T i, if survives T i j then pair T w i j else 0

private lemma tops {T : Finset Label} {i j : Label} (hj : j ∈ lowerBases T i)
    (bad : ¬ survives T i j) :
    (∀ k ∈ T, k ≤ i) ∧ (∀ k ∈ lowerBases T i, k ≤ j) := by
  have sub : T ⊆ insert i (insert j (context T i j)) := not_not.mp bad
  have hji := (mem_filter.mp hj).2
  have bound (k) (hk : k ∈ context T i j) :
      k < j ∨ (base k = base i ∧ level k < level i) := by
    rcases mem_union.mp hk with h|h
    · exact Or.inl (mem_filter.mp h).2
    · exact Or.inr (mem_filter.mp h).2
  constructor
  · intro k hk
    rcases mem_insert.mp (sub hk) with rfl | hk'
    · rfl
    rcases mem_insert.mp hk' with rfl | hk'
    · exact ((lex_iff _ _).mpr (Or.inl hji)).le
    rcases bound k hk' with h | h
    · exact (h.trans ((lex_iff _ _).mpr (Or.inl hji))).le
    · exact ((lex_iff _ _).mpr (Or.inr h)).le
  · intro k hk
    obtain ⟨ht,hki⟩ := mem_filter.mp hk
    rcases mem_insert.mp (sub ht) with rfl | hk'
    · omega
    rcases mem_insert.mp hk' with rfl | hk'
    · rfl
    rcases bound k hk' with h | h
    · exact h.le
    · omega

private lemma unique_loss {T : Finset Label} {i j p q : Label} (hi : i ∈ T)
    (hj : j ∈ lowerBases T i) (hp : p ∈ T) (hq : q ∈ lowerBases T p)
    (ha : ¬ survives T i j) (hb : ¬ survives T p q) : i = p ∧ j = q := by
  obtain ⟨a,b⟩ := tops hj ha
  obtain ⟨c,d⟩ := tops hq hb
  obtain rfl := le_antisymm (c i hi) (a p hp)
  exact ⟨rfl,le_antisymm (d j hj) (b q hq)⟩

/-- It suffices to transport all terms with a spare upper prime level. -/
theorem retained_lower (T : Finset Label) (w : Label → ℝ) (hn : ∀ i ∈ T, 0 ≤ w i)
    (hw : ∀ i ∈ T, (∑ k ∈ T.filter (fun k ↦ base k = base i), w k) ≤ 1) :
    max ((∑ k ∈ T, w k)-2) 0 ≤ retained T w := by
  classical
  have nonneg : 0 ≤ retained T w := by
    apply sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ ?_
    split
    · exact pair_nonneg T w (hn i hi) (hn j (mem_filter.mp hj).1)
    · rfl
  apply max_le _ nonneg
  have whole := expand_pairs T w hn hw
  by_cases loss : ∃ i ∈ T, ∃ j ∈ lowerBases T i, ¬ survives T i j
  · obtain ⟨p,hp,q,hq,hbad⟩ := loss
    have hqp := (mem_filter.mp hq).2
    have all : insert p (insert q (context T p q)) = T := by
      apply Subset.antisymm _ (not_not.mp hbad)
      exact insert_subset hp (insert_subset (mem_filter.mp hq).1
        (union_subset (filter_subset ..) (filter_subset ..)))
    have hq' : q ∉ context T p q := by
      intro h
      rcases mem_union.mp h with h | h
      · exact (lt_irrefl q) (mem_filter.mp h).2
      · exact hqp.ne (mem_filter.mp h).2.1
    have hp' : p ∉ insert q (context T p q) := by
      intro h
      rcases mem_insert.mp h with rfl | h
      · omega
      rcases mem_union.mp h with h | h
      · have hl := (lex_iff p q).mp (mem_filter.mp h).2
        omega
      · exact (Nat.lt_irrefl _) (mem_filter.mp h).2.2
    have one (i) (hi : i ∈ T) (j) (hj : j ∈ lowerBases T i) : pair T w i j =
        (if survives T i j then pair T w i j else 0) +
        (if i=p then (if j=q then pair T w p q else 0) else 0) := by
      by_cases hs : survives T i j
      · by_cases hi' : i=p
        · subst i
          have hj' : j ≠ q := fun e ↦ hbad (e ▸ hs)
          simp [hs,hj']
        · simp [hs,hi']
      · obtain ⟨rfl,rfl⟩ := unique_loss hi hj hp hq hs hbad
        simp [hs]
    have counted := sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ one i hi j hj
    simp_rw [sum_add_distrib] at counted
    have total : 2 * mean T w hinge = retained T w + pair T w p q := by
      rw [whole]
      simpa [retained,hp,hq] using counted
    have bound := mean_lower_two (context T p q) w hp' hq'
    rw [all] at bound
    change _ ≤ 2*mean T w hinge - pair T w p q at bound
    linarith
  · have all (i) (hi : i ∈ T) (j) (hj : j ∈ lowerBases T i) : survives T i j :=
      not_not.mp fun h ↦ loss ⟨i,hi,j,hj,h⟩
    have total : 2*mean T w hinge = retained T w := whole.trans
      (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ (ite_eq_left (all i hi j hj)).symm)
    have lower := mean_mono T w (f := fun x : ℝ ↦ x+(-1)) (g := hinge)
      (fun x ↦ by unfold hinge; grind)
    rw [mean_affine] at lower
    linarith

end ErdosSuranyi708.ValuationEnvelope

namespace ErdosSuranyi708.ValuationEnvelope
open Finset FairEnvelope

def mkLevel (p j : ℕ) : Label := toLex (p,j)

@[simp] theorem base_mk (p j : ℕ) : base (mkLevel p j) = p := rfl
@[simp] theorem level_mk (p j : ℕ) : level (mkLevel p j) = j := rfl
@[simp] theorem mk_base_level (i : Label) : mkLevel (base i) (level i) = i := rfl

private theorem level_inj (p : ℕ) : Function.Injective (mkLevel p) :=
  fun _ _ h ↦ congrArg level h

def levels (P : Finset ℕ) (e : ℕ → ℕ) : Finset Label :=
  P.biUnion fun p ↦ (Icc 1 (e p)).image (mkLevel p)

@[simp] theorem mem_levels {P : Finset ℕ} {e : ℕ → ℕ} {i : Label} :
    i ∈ levels P e ↔ base i ∈ P ∧ 0 < level i ∧ level i ≤ e (base i) := by
  constructor
  · intro hi
    obtain ⟨p,hp,hj⟩ := mem_biUnion.mp hi
    obtain ⟨j,hI,rfl⟩ := mem_image.mp hj
    exact ⟨hp,(mem_Icc.mp hI).1,(mem_Icc.mp hI).2⟩
  · rintro ⟨hp,hj,he⟩
    exact mem_biUnion.mpr ⟨base i,hp,mem_image.mpr ⟨level i,mem_Icc.mpr ⟨hj,he⟩,rfl⟩⟩

theorem sum_levels {β : Type*} [AddCommMonoid β] (P : Finset ℕ) (e : ℕ → ℕ) (v : Label → β) :
    (∑ i ∈ levels P e, v i) = ∑ p ∈ P, ∑ j ∈ Icc 1 (e p), v (mkLevel p j) := by
  unfold levels
  rw [sum_biUnion]
  · exact sum_congr rfl fun p _ ↦ sum_image (level_inj p).injOn
  · intro p _ q _ hpq
    refine disjoint_left.mpr ?_
    intro i hp hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    obtain ⟨k,_,eq⟩ := mem_image.mp hq
    exact hpq (congrArg base eq).symm

theorem card_levels (P : Finset ℕ) (e : ℕ → ℕ) :
    (levels P e).card = ∑ p ∈ P, e p := by
  simpa using sum_levels P e (fun _ ↦ (1:ℕ))

private theorem same_set (P : Finset ℕ) (e : ℕ → ℕ) {i : Label} (hi : i ∈ levels P e) :
    sameBelow (levels P e) i = (Icc 1 (level i-1)).image (mkLevel (base i)) := by
  obtain ⟨hp,hj,he⟩ := mem_levels.mp hi
  ext k
  constructor
  · intro hk
    obtain ⟨hk,eq,hl⟩ := mem_filter.mp hk
    refine mem_image.mpr ⟨level k, mem_Icc.mpr ⟨(mem_levels.mp hk).2.1,by omega⟩,?_⟩
    rw [←eq,mk_base_level]
  · intro hk
    obtain ⟨j,h,rfl⟩ := mem_image.mp hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_levels.mpr ⟨hp,h1,by simp; omega⟩,rfl,by simp; omega⟩

theorem card_context (P : Finset ℕ) (e : ℕ → ℕ) {i j : Label}
    (hi : i ∈ levels P e) (hj : j ∈ lowerBases (levels P e) i) :
    (context (levels P e) i j).card = (∑ r ∈ P.filter (· < base j), e r) +
      (level j-1) + (level i-1) := by
  obtain ⟨hj',hji⟩ := mem_filter.mp hj
  have he : lowerBases (levels P e) j = levels (P.filter (· < base j)) e := by
    ext k
    simp only [lowerBases,mem_filter,mem_levels]
    tauto
  have hs (a) (ha : a ∈ levels P e) : (sameBelow (levels P e) a).card = level a-1 := by
    rw [same_set P e ha,card_image_of_injective _ (level_inj _)]
    simp
  unfold context
  rw [card_union_of_disjoint (context_disjoint _ hji), below_split (levels P e) j,
    card_union_of_disjoint (below_disjoint ..),he,card_levels,hs _ hi,hs _ hj']

noncomputable def capped (w : ℕ → ℝ) (p j : ℕ) : ℝ := min 1 ((j:ℝ)*w p)
noncomputable def price (w : ℕ → ℝ) (i : Label) : ℝ :=
  capped w (base i) (level i) - capped w (base i) (level i-1)

theorem telescope_price (w : ℕ → ℝ) (p n : ℕ) :
    (∑ j ∈ Icc 1 n, price w (mkLevel p j)) = capped w p n := by
  induction n with
  | zero => norm_num [capped]
  | succ n ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),sum_insert (by simp),ih]
    simp [price]

theorem sum_prices (P : Finset ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ levels P e, price w i) = ∑ p ∈ P, capped w p (e p) := by
  rw [sum_levels]
  exact sum_congr rfl fun p _ ↦ telescope_price w p _

theorem price_bounds (P : Finset ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    {i : Label} (hi : i ∈ levels P e) : 0 ≤ price w i ∧ price w i ≤ 1 := by
  have hp := hw _ (mem_levels.mp hi).1
  have le : ((level i-1:ℕ):ℝ)*w (base i) ≤ (level i:ℝ)*w (base i) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (level i) 1) hp
  unfold price capped
  exact ⟨sub_nonneg.mpr (min_le_min_left _ le),by
    have hn : 0 ≤ ((level i-1:ℕ):ℝ)*w (base i) := mul_nonneg (Nat.cast_nonneg _) hp
    grind⟩

theorem base_prices (P : Finset ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ) {i : Label}
    (hi : i ∈ levels P e) :
    (∑ k ∈ (levels P e).filter (fun k ↦ base k = base i), price w k) ≤ 1 := by
  have he : (levels P e).filter (fun k ↦ base k = base i) = levels {base i} e := by
    ext k
    simp only [mem_filter,mem_levels,mem_singleton]
    have hp := (mem_levels.mp hi).1
    constructor
    · rintro ⟨⟨_,l,u⟩,b⟩
      exact ⟨b,l,u⟩
    · rintro ⟨b,l,u⟩
      exact ⟨⟨b ▸ hp,l,u⟩,b⟩
  rw [he,sum_prices,sum_singleton]
  exact min_le_left ..

def required (i j : Label) (V : Finset Label) := insert i (insert j V)
def needed (R : Finset Label) (p : ℕ) := R.sup (fun l ↦ if base l=p then level l else 0)
def dividesAt (R : Finset Label) (t : ℕ) : Prop := ∀ l ∈ R, level l ≤ t.factorization (base l)
instance (R : Finset Label) (t : ℕ) : Decidable (dividesAt R t) :=
  inferInstanceAs (Decidable (∀ l ∈ R, level l ≤ t.factorization (base l)))

theorem required_dvd (P : Finset ℕ) (R : Finset Label) {t : ℕ}
    (hp : ∀ r ∈ P, r.Prime) (hR : ∀ l ∈ R, base l ∈ P) (ht : 0 < t) :
    dividesAt R t ↔ bucketDivisor P (needed R) ∣ t := by
  rw [← Nat.factorization_le_iff_dvd (bucketDivisor_pos _ hp).ne' ht.ne']
  constructor
  · intro h p
    rw [bucketDivisor_factorization _ hp]
    split
    · apply Finset.sup_le
      intro l hl
      split
      · rename_i e
        exact e ▸ h l hl
      · omega
    · omega
  · intro h l hl
    have hh := h (base l)
    rw [bucketDivisor_factorization _ hp,ite_eq_left (hR l hl)] at hh
    exact (show level l ≤ needed R (base l) by
      simpa [needed] using le_sup (f := fun k ↦ if base k=base l then level k else 0) hl).trans hh

end ErdosSuranyi708.ValuationEnvelope
