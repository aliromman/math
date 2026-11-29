module

public import conjectures.ErdosSuranyi708.Reduction
public import Mathlib.Combinatorics.Hall.Basic



/-! Anchors for matched inputs, and at most one repair for each. -/

@[expose] public section

namespace ErdosSuranyi708
namespace Anchor
open Finset

private def upper (w : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter fun a ↦ j < w a

private theorem upper_mono (w : ℕ → ℕ) {S T : Finset ℕ} (hst : S ⊆ T) (j : ℕ) :
    upper w S j ⊆ upper w T j :=
  filter_subset_filter _ hst

/-- One new site can repair all the valuation thresholds for one new input. -/
private theorem repair_one (w : ℕ → ℕ) {S B I : Finset ℕ} {a : ℕ} (hB : B ⊆ I)
    (hold : ∀ j, (upper w S j).card ≤ (upper w B j).card)
    (hfull : ∀ j, (upper w (insert a S) j).card ≤ (upper w I j).card) :
    ∃ T ⊆ I, B ⊆ T ∧ T.card ≤ B.card + 1 ∧
      ∀ j, (upper w (insert a S) j).card ≤ (upper w T j).card := by
  classical
  let E := (range (w a)).filter fun j ↦ (upper w B j).card < (upper w (insert a S) j).card
  have memE {j : ℕ} (hj : (upper w B j).card < (upper w (insert a S) j).card) : j ∈ E := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hj⟩
    by_contra h
    have heq : upper w (insert a S) j = upper w S j := by simp [upper, filter_insert, h]
    rw [heq] at hj
    exact (hold j).not_gt hj
  by_cases hE : E.Nonempty
  · let m := E.max' hE
    have hm : m ∈ E := max'_mem E hE
    have hd := (mem_filter.mp hm).2
    obtain ⟨b, hb, hnew⟩ := exists_mem_notMem_of_card_lt_card (hd.trans_le (hfull m))
    obtain ⟨hbI, hbm⟩ := mem_filter.mp hb
    have hbB : b ∉ B := fun h ↦ hnew (mem_filter.mpr ⟨h, hbm⟩)
    refine ⟨insert b B, insert_subset hbI hB, subset_insert _ _, (card_insert_le ..), ?_⟩
    intro j
    by_cases hj : (upper w B j).card < (upper w (insert a S) j).card
    · have hjb : j < w b := (E.le_max' j (memE hj)).trans_lt hbm
      have hja := mem_range.mp (mem_filter.mp (memE hj)).1
      have hstep : (upper w (insert a S) j).card ≤ (upper w S j).card + 1 := by
        simpa [upper, filter_insert, hja] using (card_insert_le a (upper w S j))
      have hcard : (upper w (insert b B) j).card = (upper w B j).card + 1 := by
        simp [upper, filter_insert, hjb, hbB]
      rw [hcard]
      exact hstep.trans (Nat.succ_le_succ (hold j))
    · exact (le_of_not_gt hj).trans (card_le_card (upper_mono w (subset_insert _ _) j))
  · refine ⟨B, hB, Subset.rfl, by omega, ?_⟩
    intro j
    exact le_of_not_gt fun hj ↦ hE ⟨j, memE hj⟩

private theorem repair_many (w : ℕ → ℕ) (R : Finset ℕ) {S B I : Finset ℕ} (hB : B ⊆ I)
    (hold : ∀ j, (upper w S j).card ≤ (upper w B j).card)
    (hfull : ∀ j, (upper w (S ∪ R) j).card ≤ (upper w I j).card) :
    ∃ T ⊆ I, B ⊆ T ∧ T.card ≤ B.card + R.card ∧
      ∀ j, (upper w (S ∪ R) j).card ≤ (upper w T j).card := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨B, hB, Subset.rfl, by simp, by simpa using hold⟩
  | @insert r R hr ih =>
    have heq : S ∪ insert r R = insert r (S ∪ R) := by ext; simp
    rw [heq] at hfull ⊢
    obtain ⟨T, hT, hBT, hc, hcover⟩ := ih fun j ↦
      (card_le_card (upper_mono w (subset_insert r (S ∪ R)) j)).trans (hfull j)
    obtain ⟨U, hU, hTU, hu, hk⟩ := repair_one w hT hcover hfull
    refine ⟨U, hU, hBT.trans hTU, ?_, hk⟩
    rw [card_insert_of_notMem hr]
    omega

private theorem count_levels (k v : ℕ) :
    (∑ j ∈ range k, if j < v then 1 else 0) = min k v := by
  rw [sum_boole]
  have h : (range k).filter (· < v) = range (min k v) := by ext; simp
  rw [h, card_range, Nat.cast_id]

private theorem sum_le_of_upper (w : ℕ → ℕ) {S T : Finset ℕ}
    (h : ∀ j, (upper w S j).card ≤ (upper w T j).card) :
    ∑ a ∈ S, w a ≤ ∑ b ∈ T, w b := by
  classical
  let k := S.sup w
  have layers (U : Finset ℕ) :
      ∑ a ∈ U, min k (w a) = ∑ j ∈ range k, (upper w U j).card := by
    simp_rw [← count_levels]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [upper, sum_boole]
  calc
    ∑ a ∈ S, w a = ∑ a ∈ S, min k (w a) := sum_congr rfl fun a ha ↦
      (min_eq_right (le_sup (f := w) ha)).symm
    _ = _ := layers S
    _ ≤ ∑ j ∈ range k, (upper w T j).card := sum_le_sum fun j _ ↦ h j
    _ = _ := (layers T).symm
    _ ≤ _ := sum_le_sum fun _ _ ↦ min_le_right ..

private theorem interval_capacity {A : Finset ℕ} {x M p : ℕ} (hp : p.Prime)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (j : ℕ) :
    (upper (fun a ↦ a.factorization p) A j).card ≤
      (upper (fun b ↦ b.factorization p) (window x M) j).card := by
  let q := p ^ (j + 1)
  have hd {a : ℕ} (h : 0 < a) : j < a.factorization p ↔ q ∣ a :=
    (hp.pow_dvd_iff_le_factorization h.ne').symm
  have hs : upper (fun a ↦ a.factorization p) A j ⊆ (Ioc 0 M).filter (q ∣ ·) := by
    intro a h
    obtain ⟨hA, he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr (ha a hA), (hd (ha a hA).1).mp he⟩
  have ht : (window x M).filter (q ∣ ·) = upper (fun a ↦ a.factorization p) (window x M) j := by
    ext b
    simp only [upper, mem_filter, and_congr_right_iff]
    intro hb
    exact (hd (Nat.zero_lt_of_lt (mem_Ioc.mp hb).1)).symm
  calc
    _ ≤ _ := card_le_card hs
    _ = _ := Nat.Ioc_filter_dvd_card_eq_div M q
    _ ≤ _ := window_multiples_lower x M q
    _ = _ := congrArg Finset.card ht

theorem repair_prime {A H : Finset ℕ} {x M p : ℕ} (hp : p.Prime)
    (f : ℕ → ℕ) (D : ℕ → Finset ℕ) (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (hf : ∀ a ∈ H, f a ∈ window x M)
    (hi : Set.InjOn f ↑(A.filter fun a ↦ p ∈ a.primeFactors ∧ p ∉ D a))
    (hc : ∀ a ∈ A, p ∈ a.primeFactors → p ∉ D a →
      a ∈ H ∧ a.factorization p ≤ (f a).factorization p) :
    ∃ E ⊆ window x M, E.card ≤ (A.filter fun a ↦ p ∈ D a).card ∧
      ∑ a ∈ A, a.factorization p ≤ ∑ b ∈ H.image f ∪ E, b.factorization p := by
  classical
  let w (a : ℕ) := a.factorization p
  let S := A.filter fun a ↦ p ∈ a.primeFactors ∧ p ∉ D a
  let R := A.filter fun a ↦ p ∈ D a
  have hSR : S ∪ R ⊆ A := union_subset (filter_subset ..) (filter_subset ..)
  have hB : H.image f ⊆ window x M := by
    intro b hb
    obtain ⟨a, h, rfl⟩ := mem_image.mp hb
    exact hf a h
  have hold (j : ℕ) : (upper w S j).card ≤ (upper w (H.image f) j).card := by
    apply card_le_card_of_injOn f
    · intro a h
      obtain ⟨haS, hj⟩ := mem_filter.mp h
      obtain ⟨haA, hfact, hdebt⟩ := mem_filter.mp haS
      obtain ⟨haH, hle⟩ := hc a haA hfact hdebt
      exact mem_filter.mpr ⟨mem_image_of_mem f haH, hj.trans_le hle⟩
    · exact hi.mono fun _ h ↦ (mem_filter.mp h).1
  obtain ⟨T, ht, hT, hcard, hlevels⟩ := repair_many w R hB hold fun j ↦
    (card_le_card (upper_mono w hSR j)).trans (interval_capacity hp ha j)
  refine ⟨T \ H.image f, (sdiff_subset).trans ht, ?_, ?_⟩
  · rw [card_sdiff_of_subset hT]
    change T.card - (H.image f).card ≤ R.card
    omega
  · rw [union_sdiff_of_subset hT]
    have hsum : ∑ a ∈ S ∪ R, w a = ∑ a ∈ A, w a := by
      apply sum_subset hSR
      intro a haA hnot
      by_contra hne
      have hpA : p ∈ a.primeFactors := Finsupp.mem_support_iff.mpr hne
      by_cases hd : p ∈ D a
      · exact hnot (mem_union_right _ (mem_filter.mpr ⟨haA, hd⟩))
      · exact hnot (mem_union_left _ (mem_filter.mpr ⟨haA, hpA, hd⟩))
    exact hsum ▸ sum_le_of_upper w hlevels

end ErdosSuranyi708.Anchor

namespace ErdosSuranyi708.IntegralMatching
open Finset

structure Data (A : Finset ℕ) (x M : ℕ) where
  rows : Finset ℕ
  unpriced : Finset ℕ
  repairs : Finset ℕ
  defer : ℕ → ℕ
  owner : ℕ → ℕ
  anchor : ℕ → ℕ
  rows_sub : rows ⊆ A
  unpriced_sub : unpriced ⊆ A.biUnion Nat.primeFactors
  defer_inj : Set.InjOn defer ↑rows
  defer_mem : ∀ a ∈ rows, defer a ∈ unpriced ∧ defer a ∈ a.primeFactors
  owner_inj : Set.InjOn owner ↑(A.biUnion Nat.primeFactors \ unpriced)
  owner_mem : ∀ p ∈ A.biUnion Nat.primeFactors \ unpriced,
    owner p ∈ A \ rows ∧ p ∈ (owner p).primeFactors
  anchor_inj : Set.InjOn anchor ↑rows
  anchor_mem : ∀ a ∈ rows, anchor a ∈ window x M
  anchor_dvd : ∀ a ∈ rows, a / (defer a) ^ a.factorization (defer a) ∣ anchor a
  repairs_sub : repairs ⊆ window x M
  repairs_card : repairs.card ≤ rows.card
  cover : ∀ p ∈ unpriced,
    (∑ a ∈ A, a.factorization p) ≤ ∑ b ∈ rows.image anchor ∪ repairs, b.factorization p

private theorem finite_hall (s : Finset ℕ) (f : ℕ → Finset ℕ)
    (h : ∀ t ⊆ s, t.card ≤ (t.biUnion f).card) :
    ∃ g : ℕ → ℕ, Set.InjOn g ↑s ∧ ∀ a ∈ s, g a ∈ f a := by
  classical
  have hall (t : Finset s) : t.card ≤ (t.biUnion fun a ↦ f a.val).card := by
    have hi : t.image Subtype.val ⊆ s := by
      rintro _ hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact a.property
    have hc := h (t.image Subtype.val) hi
    rw [card_image_of_injective _ Subtype.val_injective] at hc
    apply hc.trans (card_le_card ?_)
    intro b hb
    obtain ⟨a, ha, hb⟩ := mem_biUnion.mp hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨v, hv, hb⟩
  obtain ⟨g,hg,hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun a : s ↦ f a.val)).mp hall
  let e (a : ℕ) := if h : a ∈ s then g ⟨a,h⟩ else 0
  have he (a : ℕ) (h : a ∈ s) : e a = g ⟨a,h⟩ := by simp [e,h]
  refine ⟨e, ?_, fun a ha ↦ (he a ha) ▸ hm ⟨a,ha⟩⟩
  intro a ha b hb eq
  rw [he a ha, he b hb] at eq
  exact congrArg Subtype.val (hg eq)

private theorem hall_side (X Y V U : Finset ℕ) (e : ℕ → ℕ → Prop)
    [DecidableRel e] (hv : V ⊆ X) (hu : U ⊆ Y)
    (hfree : ∀ a ∈ V, ∀ p ∈ U, ¬ e a p)
    (hmax : ∀ v ⊆ X, ∀ u ⊆ Y, (∀ a ∈ v, ∀ p ∈ u, ¬e a p) →
      v.card + u.card ≤ V.card + U.card) :
    ∃ g : ℕ → ℕ, Set.InjOn g ↑(X \ V) ∧
      ∀ a ∈ X \ V, g a ∈ U ∧ e a (g a) := by
  classical
  let opts := fun a ↦ U.filter (e a)
  obtain ⟨g, hg, hm⟩ := finite_hall (X \ V) opts (by
    intro S hs
    let T := S.biUnion opts
    have ht : T ⊆ U := by
      intro p hp
      obtain ⟨a, _, h⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp h).1
    have hdis : Disjoint V S := disjoint_left.mpr fun a ha hS ↦ (mem_sdiff.mp (hs hS)).2 ha
    have hXY : V ∪ S ⊆ X := union_subset hv (hs.trans sdiff_subset)
    have h := hmax (V ∪ S) hXY (U \ T) (sdiff_subset.trans hu) (by
      intro a ha p hp hap
      obtain ⟨hU, hn⟩ := mem_sdiff.mp hp
      rcases mem_union.mp ha with ha | ha
      · exact hfree a ha p hU hap
      · exact hn (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hU, hap⟩⟩))
    rw [card_union_of_disjoint hdis, card_sdiff_of_subset ht] at h
    have := card_le_card ht
    change S.card ≤ T.card
    omega)
  exact ⟨g,hg,fun a ha ↦ mem_filter.mp (hm a ha)⟩

private theorem partition (A P : Finset ℕ) (e : ℕ → ℕ → Prop) [DecidableRel e] :
    ∃ R ⊆ A, ∃ U ⊆ P, (∀ a ∈ A, ∀ p ∈ U, e a p → a ∈ R) ∧
      (∃ d : ℕ → ℕ, Set.InjOn d ↑R ∧ ∀ a ∈ R, d a ∈ U ∧ e a (d a)) ∧
      ∃ j : ℕ → ℕ, Set.InjOn j ↑(P \ U) ∧ ∀ p ∈ P \ U, j p ∈ A \ R ∧ e (j p) p := by
  classical
  let free (u : Finset ℕ) := A.filter fun a ↦ ∀ p ∈ u, ¬ e a p
  obtain ⟨U, hU, hbest⟩ := P.powerset.exists_max_image (fun u ↦ (free u).card + u.card)
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hu := mem_powerset.mp hU
  let V := free U
  have hv : V ⊆ A := filter_subset ..
  have hfree : ∀ a ∈ V, ∀ p ∈ U, ¬e a p := fun _ h ↦ (mem_filter.mp h).2
  have hmax (v : Finset ℕ) (hv' : v ⊆ A) (u : Finset ℕ) (hu' : u ⊆ P)
      (hf : ∀ a ∈ v, ∀ p ∈ u, ¬e a p) : v.card + u.card ≤ V.card + U.card := by
    have hvu : v ⊆ free u := fun a ha ↦ mem_filter.mpr ⟨hv' ha,hf a ha⟩
    exact (Nat.add_le_add_right (card_le_card hvu) _).trans (hbest u (mem_powerset.mpr hu'))
  have hd := hall_side A P V U e hv hu hfree hmax
  have hj := hall_side P A U V (fun p a ↦ e a p) hu hv (fun p hp a ha ↦ hfree a ha p hp)
    (fun u hu' v hv' hf ↦ by
      simpa [Nat.add_comm] using hmax v hv' u hu' (fun a ha p hp ↦ hf p hp a ha))
  have heq : A \ (A \ V) = V := by
    ext a
    constructor
    · intro h
      by_contra hn
      exact (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1, hn⟩)
    · intro h
      exact mem_sdiff.mpr ⟨hv h, fun hn ↦ (mem_sdiff.mp hn).2 h⟩
  refine ⟨A \ V, sdiff_subset, U, hu, ?_, hd, ?_⟩
  · intro a ha p hp hap
    exact mem_sdiff.mpr ⟨ha, fun h ↦ hfree a h p hp hap⟩
  · rwa [heq]

private theorem cofactor_anchors {A R : Finset ℕ} {x M : ℕ} (hR : R ⊆ A)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (d : ℕ → ℕ) (hi : Set.InjOn d ↑R)
    (hd : ∀ a ∈ R, d a ∈ a.primeFactors) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑R ∧ ∀ a ∈ R,
      f a ∈ window x M ∧ a / (d a) ^ a.factorization (d a) ∣ f a := by
  classical
  let co (a : ℕ) := a / (d a) ^ a.factorization (d a)
  let opts (a : ℕ) := (window x M).filter (co a ∣ ·)
  obtain ⟨f, hf, hm⟩ := finite_hall R opts (by
    intro S hS
    let u := S.biUnion opts
    have maps : S.image d ⊆ Ioc 0 u.card := by
      intro p hp
      obtain ⟨a, h, rfl⟩ := mem_image.mp hp
      obtain ⟨hapos, ham⟩ := ha a (hR (hS h))
      have he := hd a (hS h)
      have hep : a.factorization (d a) ≠ 0 := Finsupp.mem_support_iff.mp he
      have hc : 0 < co a := Nat.div_pos (Nat.ordProj_le _ hapos.ne') (Nat.ordProj_pos ..)
      have hprod : co a * (d a) ^ a.factorization (d a) = a :=
        Nat.div_mul_cancel (Nat.ordProj_dvd a (d a))
      have hq : (d a) ^ a.factorization (d a) ≤ M / co a :=
        (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm, hprod]; exact ham)
      exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors he).pos,
        (Nat.le_self_pow hep _).trans (hq.trans ((window_multiples_lower x M _).trans
          (card_le_card (subset_biUnion_of_mem opts h))))⟩
    have hc := card_le_card maps
    rw [card_image_of_injOn (hi.mono hS)] at hc
    simpa [u] using hc)
  exact ⟨f,hf,fun a h ↦ mem_filter.mp (hm a h)⟩

theorem exists_data (A : Finset ℕ) (x M : ℕ) (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    Nonempty (Data A x M) := by
  classical
  let P := A.biUnion Nat.primeFactors
  obtain ⟨R,hR,U,hU,hclose,⟨d,hd,hdmem⟩,j,hj,hjmem⟩ :=
    partition A P (fun a p ↦ p ∈ a.primeFactors)
  obtain ⟨f,hf,hfm⟩ := cofactor_anchors (x := x) hR ha d hd (fun a h ↦ (hdmem a h).2)
  let debt (a : ℕ) : Finset ℕ := if a ∈ R then {d a} else ∅
  have debt_eq (a p : ℕ) : p ∈ debt a ↔ a ∈ R ∧ d a = p := by
    by_cases h : a ∈ R <;> simp [debt,h,eq_comm]
  have repair (p : ℕ) (hp : p ∈ U) :
      ∃ Z ⊆ window x M, Z.card ≤ (R.filter (fun a ↦ d a = p)).card ∧
        (∑ a ∈ A, a.factorization p) ≤ ∑ b ∈ R.image f ∪ Z, b.factorization p := by
    have hprime : p.Prime := by
      obtain ⟨a,_,ha'⟩ := mem_biUnion.mp (hU hp)
      exact Nat.prime_of_mem_primeFactors ha'
    have hs : Set.InjOn f ↑(A.filter fun a ↦ p ∈ a.primeFactors ∧ p ∉ debt a) := by
      apply hf.mono
      intro a h
      have h' := mem_filter.mp h
      exact hclose a h'.1 p hp h'.2.1
    have hc (a : ℕ) (hA : a ∈ A) (hpa : p ∈ a.primeFactors) (hn : p ∉ debt a) :
        a ∈ R ∧ a.factorization p ≤ (f a).factorization p := by
      have hr := hclose a hA p hp hpa
      have hne : p ≠ d a := fun eq ↦ hn ((debt_eq a p).mpr ⟨hr,eq.symm⟩)
      have hfa : f a ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp (hfm a hr).1).1).ne'
      have hv := (Nat.factorization_le_iff_dvd
        (Nat.ordCompl_pos (d a) (ha a hA).1.ne').ne' hfa).mpr (hfm a hr).2
      rw [Nat.factorization_ordCompl] at hv
      exact ⟨hr, by simpa [Finsupp.erase_ne hne] using hv p⟩
    have eq : (A.filter fun a ↦ p ∈ debt a) = R.filter (fun a ↦ d a = p) := by
      ext a
      simp only [mem_filter,debt_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR h.1,h⟩⟩
    simpa [eq] using Anchor.repair_prime (A := A) hprime f debt ha
      (fun a h ↦ (hfm a h).1) hs hc
  choose! E hE hs hsum using repair
  refine ⟨⟨R,U,U.biUnion E,d,j,f,hR,hU,hd,hdmem,hj,hjmem,hf,
    (fun a h ↦ (hfm a h).1),(fun a h ↦ (hfm a h).2),?_,?_,?_⟩⟩
  · intro b hb
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hb
    exact hE p hp h
  · calc
      (U.biUnion E).card ≤ ∑ p ∈ U, (E p).card := card_biUnion_le
      _ ≤ ∑ p ∈ U, (R.filter fun a ↦ d a = p).card := sum_le_sum hs
      _ = R.card := (card_eq_sum_card_fiberwise (fun a h ↦ (hdmem a h).1)).symm
  · intro p hp
    exact (hsum p hp).trans (sum_le_sum_of_subset
      (union_subset_union_right (subset_biUnion_of_mem E hp)))

theorem Data.anchor_factor {A : Finset ℕ} {x M a p : ℕ} (D : Data A x M)
    (ha : a ≠ 0) (hr : a ∈ D.rows) (hp : p ∉ D.unpriced) :
    a.factorization p ≤ (D.anchor a).factorization p := by
  have hn : p ≠ D.defer a := fun eq ↦ hp (eq ▸ (D.defer_mem a hr).1)
  have hb := (Nat.zero_lt_of_lt (mem_Ioc.mp (D.anchor_mem a hr)).1).ne'
  have h := (Nat.factorization_le_iff_dvd (Nat.ordCompl_pos (D.defer a) ha).ne' hb).mpr
    (D.anchor_dvd a hr)
  rw [Nat.factorization_ordCompl] at h
  simpa [Finsupp.erase_ne hn] using h p

end ErdosSuranyi708.IntegralMatching
