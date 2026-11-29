module

public import conjectures.ErdosSuranyi708.Pointwise.SieveCore
public import conjectures.ErdosSuranyi708.Pointwise.ValuationPairs
public import conjectures.ErdosSuranyi708.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace ErdosSuranyi708.ValuationEnvelope
open Finset

def GeometricTransfer : Prop :=
  ∀ (S : Finset ℕ) (y x L : ℕ), (∀ p ∈ S, p.Prime ∧ p ≤ y) → 0 < L →
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬∀ p ∈ t.primeFactors, p ≤ y), GeometricSieve.weight S t) ≤
      ∑ t ∈ window x L, GeometricSieve.weight S t

theorem weighted_multiples (geo : GeometricTransfer) (S : Finset ℕ) (y x M d : ℕ) (hd : 0 < d)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ y) (keep : ℕ → Prop) [DecidablePred keep]
    (hk : ∀ t ∈ window 0 M, keep t → d ∣ t → ¬∀ p ∈ (t/d).primeFactors, p ≤ y) :
    (∑ t ∈ window 0 M, if keep t then (if d ∣ t then GeometricSieve.weight S (t/d) else 0) else 0) ≤
      ∑ t ∈ window x M, if d ∣ t then GeometricSieve.weight S (t/d) else 0 := by
  let rough (j : ℕ) : Prop := ¬∀ p ∈ j.primeFactors, p ≤ y
  let : DecidablePred rough := fun j ↦ inferInstanceAs (Decidable (¬∀ p ∈ j.primeFactors, p ≤ y))
  have source : (∑ t ∈ window 0 M, if keep t then (if d ∣ t then GeometricSieve.weight S (t/d) else 0) else 0) ≤
      ∑ t ∈ window 0 M, if d ∣ t then (if rough (t/d) then GeometricSieve.weight S (t/d) else 0) else 0 := by
    refine sum_le_sum fun t ht ↦ ?_
    by_cases h : keep t
    · by_cases hdt : d ∣ t
      · have hr : rough (t/d) := hk t ht h hdt
        simp only [h,hdt,hr,ite_true,le_refl]
      · simp [h,hdt]
    · by_cases hdt : d ∣ t <;> simp [h,hdt]
      split <;> first | exact pow_nonneg (by norm_num) _ | rfl
  rw [GeometricSieve.mass_quotients (fun t ↦ if rough t then GeometricSieve.weight S t else 0) _ _ hd] at source
  simp only [Nat.zero_div,zero_add,tsub_zero] at source
  rw [GeometricSieve.mass_quotients (GeometricSieve.weight S) x M hd]
  refine source.trans ?_
  have hL : M/d ≤ (x+M)/d-x/d := by
    have := Nat.div_add_div_le_add_div (x := x) (y := M) (z := d)
    omega
  have hsub : window (x/d) (M/d) ⊆ window (x/d) ((x+M)/d-x/d) := fun j hj ↦
    mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2.trans (Nat.add_le_add_left hL _)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ pow_nonneg (by norm_num) _))
  unfold GeometricSieve.mass
  rw [←sum_filter]
  by_cases h : 0 < M/d
  · exact geo S y (x/d) (M/d) hs h
  · simp [Nat.eq_zero_of_not_pos h,window]

end ErdosSuranyi708.ValuationEnvelope

namespace ErdosSuranyi708.ValuationEnvelope
open Finset FairEnvelope

private lemma level_ext {i j : Label} (h : base i = base j) (l : level i = level j) : i = j := by
  rw [← mk_base_level i, ← mk_base_level j,h,l]

private lemma rough_quotient (P : Finset ℕ) (H : ℕ → ℕ) (t : ℕ)
    (hp : ∀ r ∈ P, r.Prime) (ht : 0 < t)
    {i j : Label} {V : Finset Label} (hi : i ∈ levels P H)
    (hj : j ∈ lowerBases (levels P H) i) (hV : V ⊆ context (levels P H) i j)
    (hdt : bucketDivisor P (needed (required i j V)) ∣ t)
    (hk : survives (levels P t.factorization) i j) :
    ¬∀ r ∈ (t / bucketDivisor P (needed (required i j V))).primeFactors, r ≤ base j - 1 := by
  set R := required i j V
  set d := bucketDivisor P (needed R)
  have hd : 0 < d := bucketDivisor_pos _ hp
  obtain ⟨k,hkT,hn⟩ := not_subset.mp hk
  have hKi : k ≠ i := fun h ↦ hn (mem_insert.mpr (Or.inl h))
  have hKj : k ≠ j := fun h ↦ hn (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl h))))
  have hnc : k ∉ context (levels P t.factorization) i j := fun h ↦
    hn (mem_insert_of_mem (mem_insert_of_mem h))
  have hkl : ¬ k < j := fun h ↦ hnc (mem_union_left _ (mem_filter.mpr ⟨hkT,h⟩))
  have hks : ¬ (base k = base i ∧ level k < level i) := fun h ↦
    hnc (mem_union_right _ (mem_filter.mpr ⟨hkT,h⟩))
  have hji := (mem_filter.mp hj).2
  have hJ : base j ≤ base k := le_of_not_gt (fun h ↦ hkl ((lex_iff _ _).mpr (Or.inl h)))
  have hIrank (be : base k = base i) : level i < level k := by
    have hne : level k ≠ level i := fun e ↦ hKi (level_ext be e)
    have h' : ¬ level k < level i := fun h ↦ hks ⟨be,h⟩
    omega
  have hJrank (be : base k = base j) : level j < level k := by
    have hne : level k ≠ level j := fun e ↦ hKj (level_ext be e)
    have h' : ¬level k < level j := fun h ↦ hkl ((lex_iff _ _).mpr (Or.inr ⟨be,h⟩))
    omega
  have hR (l) (hl : l ∈ R) (hb : base l = base k) : level l < level k := by
    rcases mem_insert.mp hl with rfl | hl
    · exact hIrank hb.symm
    rcases mem_insert.mp hl with rfl | hl
    · exact hJrank hb.symm
    rcases mem_union.mp (hV hl) with h | h
    · have bl := (lex_iff l j).mp (mem_filter.mp h).2
      have be : base k = base j := by omega
      have bound := hJrank be
      omega
    · obtain ⟨be,bl⟩ := (mem_filter.mp h).2
      exact bl.trans (hIrank (hb.symm.trans be))
  obtain ⟨hkp,hkpos,hkt⟩ := mem_levels.mp hkT
  have hdlev : needed R (base k) ≤ level k-1 := by
    apply Finset.sup_le
    intro l hl
    split
    · rename_i hb
      exact Nat.le_sub_one_of_lt (hR l hl hb)
    · omega
  have hdiv : 0 < t/d := Nat.div_pos (Nat.le_of_dvd ht hdt) hd
  have he : t.factorization (base k) = d.factorization (base k) + (t/d).factorization (base k) := by
    conv_lhs => rw [←Nat.mul_div_cancel' hdt]
    rw [Nat.factorization_mul hd.ne' hdiv.ne', Finsupp.add_apply]
  have hdv : d.factorization (base k) = needed R (base k) := by
    rw [bucketDivisor_factorization _ hp,ite_eq_left hkp]
  have hpos : 0 < (t/d).factorization (base k) := by omega
  have hmem : base k ∈ (t/d).primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact hpos.ne'
  have hbase : 0 < base j := (hp _ (mem_levels.mp (mem_filter.mp hj).1).1).pos
  intro smooth
  have := smooth (base k) hmem
  omega

private noncomputable def seedSum (U : Finset Label) (f : Label → Label → Finset Label → ℝ) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ lowerBases U i, ∑ V ∈ (context U i j).powerset, f i j V

private lemma commute (U : Finset Label) (I : Finset ℕ) (f : ℕ → Label → Label → Finset Label → ℝ) :
    (∑ t ∈ I, seedSum U (f t)) = seedSum U (fun i j V ↦ ∑ t ∈ I, f t i j V) := by
  unfold seedSum
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_comm

private lemma context_mem {T U : Finset Label} (hs : T ⊆ U) (i j l : Label) :
    l ∈ context T i j ↔ l ∈ context U i j ∧ l ∈ T := by
  simp only [context,labelsBelow,sameBelow,mem_filter,mem_union]
  tauto

private lemma project (T U : Finset Label) (hs : T ⊆ U) (f : Label → Label → Finset Label → ℝ) :
    seedSum U (fun i j V ↦ if required i j V ⊆ T then f i j V else 0) = seedSum T f := by
  classical
  unfold seedSum
  symm
  refine sum_subset_zero_on_sdiff hs ?_ ?_
  · intro i hi
    obtain ⟨_,hn⟩ := mem_sdiff.mp hi
    exact sum_eq_zero fun j _ ↦ sum_eq_zero fun V _ ↦ by
      simp [required,insert_subset_iff,hn]
  · intro i hi
    have sub : lowerBases T i ⊆ lowerBases U i := fun j hj ↦
      mem_filter.mpr ⟨hs (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
    refine sum_subset_zero_on_sdiff sub ?_ ?_
    · intro j hj
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hj
      have hjT : j ∉ T := fun h ↦ hn (mem_filter.mpr ⟨h,(mem_filter.mp hu).2⟩)
      exact sum_eq_zero fun V _ ↦ by simp [required,insert_subset_iff,hjT]
    · intro j hj
      have hjT := (mem_filter.mp hj).1
      have subV : (context T i j).powerset ⊆ (context U i j).powerset :=
        powerset_mono.mpr fun l hl ↦ ((context_mem hs i j l).mp hl).1
      refine sum_subset_zero_on_sdiff subV ?_ ?_
      · intro V hV
        obtain ⟨hU,hT⟩ := mem_sdiff.mp hV
        have hn : ¬ required i j V ⊆ T := by
          intro h
          apply hT
          refine mem_powerset.mpr fun l hl ↦ (context_mem hs i j l).mpr
            ⟨mem_powerset.mp hU hl,h (mem_insert_of_mem (mem_insert_of_mem hl))⟩
        simp [hn]
      · intro V hV
        have hv : V ⊆ T := fun l hl ↦ ((context_mem hs i j l).mp (mem_powerset.mp hV hl)).2
        simp [required,insert_subset_iff,hi,hjT,hv]

private noncomputable def raw (P : Finset ℕ) (w : Label → ℝ) (t : ℕ) (i j : Label) (V : Finset Label) : ℝ :=
  if required i j V ⊆ levels P t.factorization then
    ((1/2:ℝ) * (1/2:ℝ)^(context (levels P t.factorization) i j).card) *
      crossingLength (∑ l ∈ V, w l) (w i) (w j) else 0

private lemma at_site (P : Finset ℕ) (w : Label → ℝ) (t : ℕ) (U : Finset Label)
    (hs : levels P t.factorization ⊆ U) (c : Label → Label → ℝ) :
    seedSum U (fun i j V ↦ c i j * raw P w t i j V) =
      ∑ i ∈ levels P t.factorization, ∑ j ∈ lowerBases (levels P t.factorization) i,
        c i j * pair (levels P t.factorization) w i j := by
  simp only [raw,mul_ite,mul_zero]
  rw [project _ _ hs]
  unfold seedSum
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  unfold pair mean
  simp only [mul_assoc,mul_sum]

private theorem seed_le (geo : GeometricTransfer) (P : Finset ℕ) (H : ℕ → ℕ) (w : Label → ℝ)
    (hp : ∀ r ∈ P, r.Prime) (hw : ∀ l ∈ levels P H, 0 ≤ w l) (x M : ℕ)
    {i j : Label} {V : Finset Label} (hi : i ∈ levels P H) (hj : j ∈ lowerBases (levels P H) i)
    (hV : V ∈ (context (levels P H) i j).powerset) :
    (∑ t ∈ window 0 M, if survives (levels P t.factorization) i j then raw P w t i j V else 0) ≤
      ∑ t ∈ window x M, raw P w t i j V := by
  let R := required i j V
  let S := P.filter (· < base j)
  let d := bucketDivisor P (needed R)
  have hd : 0 < d := bucketDivisor_pos _ hp
  have jT := (mem_filter.mp hj).1
  have hji := (mem_filter.mp hj).2
  have hVS := mem_powerset.mp hV
  have hRT : R ⊆ levels P H := insert_subset hi (insert_subset jT
    (hVS.trans (union_subset (filter_subset ..) (filter_subset ..))))
  have hRP : ∀ l ∈ R, base l ∈ P := fun l hl ↦ (mem_levels.mp (hRT hl)).1
  have present (t : ℕ) (ht : 0 < t) : R ⊆ levels P t.factorization ↔ d ∣ t := by
    rw [← required_dvd P R hp hRP ht]
    exact ⟨fun h l hl ↦ (mem_levels.mp (h hl)).2.2,fun h l hl ↦
      mem_levels.mpr ⟨hRP l hl,(mem_levels.mp (hRT hl)).2.1,h l hl⟩⟩
  let A := (∑ r ∈ S, d.factorization r)+(level j-1)+(level i-1)
  let c := ((1/2:ℝ)*(1/2:ℝ)^A)*crossingLength (∑ l ∈ V, w l) (w i) (w j)
  have cn : 0 ≤ c := mul_nonneg (by positivity) (crossingLength_nonneg (hw i hi) (hw j jT))
  have weight_at (t : ℕ) (ht : 0 < t) :
      raw P w t i j V = c * (if d ∣ t then GeometricSieve.weight S (t/d) else 0) := by
    change (if R ⊆ levels P t.factorization then _ else 0) = _
    by_cases hdt : d ∣ t
    · have hsub := (present t ht).mpr hdt
      simp only [hdt,hsub,ite_true]
      have hiT := hsub (mem_insert_self ..)
      have hjT := hsub (mem_insert_of_mem (mem_insert_self ..))
      have hdiv : 0 < t/d := Nat.div_pos (Nat.le_of_dvd ht hdt) hd
      have split_sum : (∑ r ∈ S, t.factorization r) =
          (∑ r ∈ S, d.factorization r) + ∑ r ∈ S, (t/d).factorization r := by
        rw [←sum_add_distrib]
        refine sum_congr rfl fun r _ ↦ ?_
        conv_lhs => rw [←Nat.mul_div_cancel' hdt]
        rw [Nat.factorization_mul hd.ne' hdiv.ne', Finsupp.add_apply]
      have hcard : (context (levels P t.factorization) i j).card =
          A + ∑ r ∈ S, (t/d).factorization r := by
        have he := card_context P t.factorization hiT (mem_filter.mpr ⟨hjT,hji⟩)
        change _ = (∑ r ∈ S, t.factorization r) + _ + _ at he
        dsimp only [A]
        omega
      rw [hcard,pow_add]
      unfold GeometricSieve.weight
      dsimp only [c]
      ring
    · have hn := (present t ht).not.mpr hdt
      simp [hdt,hn]
  have he := weighted_multiples geo S (base j-1) x M d hd (fun r hr ↦
    ⟨hp r (mem_filter.mp hr).1,Nat.le_sub_one_of_lt (mem_filter.mp hr).2⟩)
    (fun t ↦ survives (levels P t.factorization) i j) (fun t ht hsp hdt ↦
      rough_quotient P H t hp (mem_Ioc.mp ht).1 hi hj hVS hdt hsp)
  have scaled := mul_le_mul_of_nonneg_left he cn
  rw [mul_sum,mul_sum] at scaled
  have source (t) (ht : t ∈ window 0 M) :
      (if survives (levels P t.factorization) i j then raw P w t i j V else 0) =
        c * (if survives (levels P t.factorization) i j then
            (if d ∣ t then GeometricSieve.weight S (t/d) else 0) else 0) := by
    by_cases h : survives (levels P t.factorization) i j <;> simp [h,weight_at t (mem_Ioc.mp ht).1]
  rwa [sum_congr rfl source,sum_congr rfl (fun t (ht : t ∈ window x M) ↦
    weight_at t (by have := (mem_Ioc.mp ht).1; omega))]

noncomputable def retainedValue (P : Finset ℕ) (w : ℕ → ℝ) (t : ℕ) : ℝ :=
  2 * mean (levels P t.factorization) (price w) hinge

private theorem score_eq (P : Finset ℕ) (w : ℕ → ℝ) (t : ℕ) :
    (∑ i ∈ levels P t.factorization, price w i) = cappedScore P w t := by
  simp [sum_prices,capped,cappedScore,mul_comm]

theorem score_transfer (geo : GeometricTransfer) (P : Finset ℕ) (w : ℕ → ℝ)
    (x M : ℕ) (hp : ∀ r ∈ P, r.Prime) (hw : ∀ r ∈ P, 0 ≤ w r) :
    (∑ t ∈ window 0 M, max (cappedScore P w t-2) 0) ≤
      ∑ t ∈ window x M, retainedValue P w t := by
  let I := window 0 M ∪ window x M
  let H (r : ℕ) := I.sup fun t ↦ t.factorization r
  let U := levels P H
  let T (t : ℕ) := levels P t.factorization
  have sub (t) (ht : t ∈ I) : T t ⊆ U := by
    intro i hi
    obtain ⟨hr,hp',h'⟩ := mem_levels.mp hi
    exact mem_levels.mpr ⟨hr,hp',h'.trans (le_sup (f := fun t : ℕ ↦ t.factorization (base i)) ht)⟩
  have source (t) (ht : t ∈ window 0 M) : retained (T t) (price w) = seedSum U
      (fun i j V ↦ if survives (T t) i j then raw P (price w) t i j V else 0) := by
    have h := at_site P (price w) t U (sub t (mem_union_left _ ht))
      (fun i j ↦ if survives (T t) i j then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at h
    exact h.symm
  have target (t) (ht : t ∈ window x M) : retainedValue P w t =
      seedSum U (fun i j V ↦ raw P (price w) t i j V) := by
    have h := at_site P (price w) t U (sub t (mem_union_right _ ht)) (fun _ _ ↦ 1)
    simp only [one_mul] at h
    exact (expand_pairs (T t) (price w) (fun i hi ↦ (price_bounds P _ w hw hi).1)
      (fun _ hi ↦ base_prices P _ w hi)).trans h.symm
  have source_le (t) : max (cappedScore P w t-2) 0 ≤ retained (T t) (price w) := by
    rw [←score_eq]
    exact retained_lower (T t) (price w) (fun i hi ↦ (price_bounds P _ w hw hi).1)
      (fun _ hi ↦ base_prices P _ w hi)
  refine (sum_le_sum fun t (_ : t ∈ window 0 M) ↦ source_le t).trans ?_
  rw [sum_congr rfl source,sum_congr rfl target,commute,commute]
  exact sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ sum_le_sum fun V hV ↦
    seed_le geo P H (price w) hp (fun l hl ↦ (price_bounds P H w hw hl).1) x M hi hj hV

theorem target_bonus (P : Finset ℕ) (w : ℕ → ℝ) (t : ℕ) (hw : ∀ r ∈ P, 0 ≤ w r) :
    min 1 (hinge (cappedScore P w t)) ≤
      2 * (hinge (cappedScore P w t) - retainedValue P w t) := by
  rw [←score_eq]
  exact sharp_chord _ _ (fun i hi ↦ price_bounds P _ w hw hi)

theorem retainedValue_le (P : Finset ℕ) (w : ℕ → ℝ) (t : ℕ) (hw : ∀ r ∈ P, 0 ≤ w r) :
    retainedValue P w t ≤ hinge (cappedScore P w t) := by
  have hn : 0 ≤ min 1 (hinge (cappedScore P w t)) :=
    le_min zero_le_one (le_max_right _ _)
  linarith [target_bonus P w t hw]

theorem sharpened_hinge_of_sieve (geo : GeometricTransfer) (P : Finset ℕ) (w : ℕ → ℝ)
    (x M : ℕ) (hp : ∀ r ∈ P, r.Prime) (hw : ∀ r ∈ P, 0 ≤ w r) :
    (∑ t ∈ window 0 M, max (cappedScore P w t-2) 0) ≤
      ∑ t ∈ window x M, (hinge (cappedScore P w t) - min 1 (hinge (cappedScore P w t))/2) := by
  refine (score_transfer geo P w x M hp hw).trans (sum_le_sum fun t _ ↦ ?_)
  linarith [target_bonus P w t hw]

end ErdosSuranyi708.ValuationEnvelope
