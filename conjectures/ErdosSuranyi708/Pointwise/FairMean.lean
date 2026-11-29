module

public import conjectures.ErdosSuranyi708.Crossing
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-! Means of a concave score, compressed onto a shorter support. -/

@[expose] public section

namespace ErdosSuranyi708.FairEnvelope
open Finset
variable {α : Type*} [DecidableEq α]

noncomputable def mean (T : Finset α) (w : α → ℝ) (f : ℝ → ℝ) : ℝ :=
  (1/2:ℝ)^T.card * ∑ V ∈ T.powerset, f (∑ i ∈ V, w i)

omit [DecidableEq α] in
@[simp] theorem mean_empty (w : α → ℝ) (f : ℝ → ℝ) : mean ∅ w f = f 0 := by simp [mean]

theorem mean_insert {T : Finset α} {p : α} (hp : p ∉ T) (w : α → ℝ) (f : ℝ → ℝ) :
    mean (insert p T) w f = (mean T w f + mean T w (fun x ↦ f (x+w p)))/2 := by
  rw [mean,mean,mean,card_insert_of_notMem hp,sum_powerset_insert hp,pow_succ]
  have he : (∑ V ∈ T.powerset, f (∑ i ∈ insert p V, w i)) =
      ∑ V ∈ T.powerset, f ((∑ i ∈ V, w i)+w p) :=
    sum_congr rfl fun V hV ↦ by rw [sum_insert (fun h ↦ hp (mem_powerset.mp hV h)),add_comm]
  rw [he]
  ring

theorem mean_affine (T : Finset α) (w : α → ℝ) (c : ℝ) :
    mean T w (fun x ↦ x+c) = (∑ p ∈ T, w p)/2+c := by
  induction T using Finset.induction_on generalizing c with
  | empty => simp
  | insert p T hp ih =>
    rw [mean_insert hp, ih, show (fun x ↦ x+w p+c) = (fun x ↦ x+(w p+c)) by
      funext x; ring, ih, sum_insert hp]
    ring

omit [DecidableEq α] in
theorem mean_mono (T : Finset α) (w : α → ℝ) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    mean T w f ≤ mean T w g := mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ h _) (by positivity)

omit [DecidableEq α] in
theorem mean_add (T : Finset α) (w : α → ℝ) (f g : ℝ → ℝ) :
    mean T w (fun x ↦ f x+g x) = mean T w f + mean T w g := by
  simp [mean, sum_add_distrib,mul_add]

omit [DecidableEq α] in
theorem mean_sub (T : Finset α) (w : α → ℝ) (f g : ℝ → ℝ) :
    mean T w (fun x ↦ f x-g x) = mean T w f - mean T w g := by
  simp [mean, sum_sub_distrib,mul_sub]

omit [DecidableEq α] in
theorem mean_mul (T : Finset α) (w : α → ℝ) (f : ℝ → ℝ) (c : ℝ) :
    mean T w (fun x ↦ f x*c) = mean T w f * c := by simp [mean, ←sum_mul,mul_assoc]

omit [DecidableEq α] in
theorem mean_local (T : Finset α) {w v : α → ℝ} (he : ∀ i ∈ T, w i = v i) (f : ℝ → ℝ) :
    mean T w f = mean T v f := by
  unfold mean
  congr 1
  exact sum_congr rfl fun U hU ↦ congrArg f (sum_congr rfl fun i hi ↦ he i (mem_powerset.mp hU hi))

theorem mean_union (A B : Finset α) (h : Disjoint A B) (w : α → ℝ) (f : ℝ → ℝ) :
    mean (A∪B) w f = mean A w (fun y ↦ mean B w (fun z ↦ f (z+y))) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | insert p A hp ih =>
    obtain ⟨hpB,hAB⟩ := disjoint_insert_left.mp h
    rw [insert_union,mean_insert (by simp [hp,hpB]),mean_insert hp,ih hAB,ih hAB]
    simp only [add_assoc]

theorem mean_lower_two (T : Finset α) (w : α → ℝ) {p q : α}
    (hp : p ∉ insert q T) (hq : q ∉ T) :
    (∑ v ∈ insert p (insert q T), w v) - 2 ≤
      2 * mean (insert p (insert q T)) w hinge -
      (1/2) * mean T w (fun x ↦ crossingLength x (w p) (w q)) := by
  have h (x : ℝ) :
      (x+((w p+w q)/2-1))*4 ≤ hinge x + hinge (x+w q) + hinge (x+w p) +
          hinge (x+w q+w p) - crossingLength x (w p) (w q) := by
    unfold crossingLength increment hinge
    grind
  have hm := mean_mono T w h
  rw [mean_mul, mean_affine, mean_sub, mean_add, mean_add, mean_add] at hm
  rw [sum_insert hp, sum_insert hq, mean_insert hp, mean_insert hq, mean_insert hq]
  linarith

private lemma compress {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hB : b ≤ 1) (x : ℝ) :
    hinge (x+a) + hinge (x+b) ≤
      hinge (x+max (a+b-1) 0) + hinge (x+min 1 (a+b)) := by
  unfold hinge
  grind

private lemma mean_compress (T : Finset α) (w : α → ℝ) {p q : α} (hp : p ∈ T)
    (hq : q ∈ T) (hpq : p ≠ q) (hw₀ : 0 ≤ w p) (hw₁ : w p ≤ w q) (hw₂ : w q ≤ 1) :
    let v i := if i=p then max (w p+w q-1) 0 else if i=q then min 1 (w p+w q) else w i
    mean T w hinge ≤ mean T v hinge := by
  dsimp only
  let v i := if i=p then max (w p+w q-1) 0 else if i=q then min 1 (w p+w q) else w i
  let U := (T.erase p).erase q
  have hq' : q ∈ T.erase p := mem_erase.mpr ⟨hpq.symm,hq⟩
  have hpn : p ∉ insert q U := by simp [U,hpq]
  have hqn : q ∉ U := by simp [U]
  have he : insert p (insert q U) = T := by rw [show insert q U = T.erase p by
    exact insert_erase hq',insert_erase hp]
  have eq (f : ℝ → ℝ) : mean U v f = mean U w f := mean_local _ (fun i hi ↦ by
    have hi' := mem_erase.mp hi
    simp [v,hi'.1,(mem_erase.mp hi'.2).1]) _
  change mean T w hinge ≤ mean T v hinge
  rw [←he,mean_insert hpn,mean_insert hpn,mean_insert hqn,mean_insert hqn,mean_insert hqn,mean_insert hqn]
  simp only [eq]
  have hvp : v p = max (w p+w q-1) 0 := by simp [v]
  have hvq : v q = min 1 (w p+w q) := by simp [v,hpq.symm]
  have hs : v p + v q = w p + w q := by rw [hvp,hvq]; grind
  have corr := mean_mono U w (fun x ↦ compress hw₀ hw₁ hw₂ x)
  rw [mean_add,mean_add,←hvp,←hvq] at corr
  have he₂ : (fun x : ℝ ↦ hinge (x+v q+v p)) =
      (fun x ↦ hinge (x+w q+w p)) := by
    funext x
    congr 1
    linarith
  rw [he₂]
  linarith

private lemma unit_case (T : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1) (hs : (∑ i ∈ T, w i) ≤ 2)
    (hsmall : ((T.filter fun i ↦ 0 < w i ∧ w i < 1).card) ≤ 1) :
    4 * mean T w hinge ≤ hinge (∑ i ∈ T, w i) := by
  classical
  let pos := T.filter (fun i ↦ 0 < w i)
  have hsub : pos ⊆ T := filter_subset ..
  have hsum : (∑ i ∈ T, w i) = ∑ i ∈ pos, w i :=
    (sum_subset hsub (fun p hp hnot ↦ by
      have := hw p hp
      have h := fun hpos : 0 < w p ↦ hnot (mem_filter.mpr ⟨hp,hpos⟩)
      exact le_antisymm (le_of_not_gt h) this.1)).symm
  have hzero (p) (hp : p ∈ T \ pos) : w p = 0 := by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    have := hw p ht
    have h := fun hpos : 0 < w p ↦ hn (mem_filter.mpr ⟨ht,hpos⟩)
    exact le_antisymm (le_of_not_gt h) this.1
  have delete_zero (U : Finset α) (hU : ∀ p ∈ U, w p = 0) (f : ℝ → ℝ) :
      mean U w f = f 0 := by
    induction U using Finset.induction_on generalizing f with
    | empty => simp
    | insert p U hp ih =>
      have hz := hU p (mem_insert_self ..)
      have ht : ∀ i ∈ U, w i = 0 := fun _ hi ↦ hU _ (mem_insert_of_mem hi)
      rw [mean_insert hp, hz, ih ht, ih ht]
      simp
  have hm : mean T w hinge = mean pos w hinge := by
    have hu : pos ∪ (T \ pos) = T := union_sdiff_of_subset hsub
    rw [←hu,mean_union pos _ disjoint_sdiff]
    simp only [delete_zero _ hzero,zero_add]
  have pc : pos.card ≤ 2 := by
    let S := T.filter fun i ↦ 0 < w i ∧ w i < 1
    have hST : S ⊆ pos := fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
    have ones (p) (hp : p ∈ pos \ S) : w p = 1 := by
      obtain ⟨hpos,hn⟩ := mem_sdiff.mp hp
      obtain ⟨ht,hh⟩ := mem_filter.mp hpos
      have hh' := hw p ht
      have h := fun hw' : w p < 1 ↦ hn (mem_filter.mpr ⟨ht,hh,hw'⟩)
      exact le_antisymm hh'.2 (le_of_not_gt h)
    have e : (∑ p ∈ pos \ S, w p) = ((pos \ S).card : ℝ) := by
      calc _ = ∑ _p ∈ pos \ S, (1:ℝ) := sum_congr rfl fun p hp ↦ ones p hp
           _ = _ := by simp
    have ha := sum_sdiff hST (f := w)
    rw [e,←hsum] at ha
    by_contra! bad
    have hsc : S.card ≤ 1 := hsmall
    have hcard := card_sdiff_of_subset hST
    have hcard' : 2 ≤ (pos \ S).card := by omega
    have hlo : (2:ℝ) ≤ (pos \ S).card := by exact_mod_cast hcard'
    have hsumpos : 0 ≤ ∑ p ∈ S, w p := sum_nonneg fun p hp ↦ (hw p (mem_filter.mp hp).1).1
    have hc : (pos \ S).card = 2 := by
      have : ((pos \ S).card : ℝ) ≤ 2 := by linarith
      exact_mod_cast le_antisymm this hlo
    have hne : S.Nonempty := card_pos.mp (by omega)
    have hstrict : 0 < ∑ p ∈ S, w p := sum_pos (fun p hp ↦ (mem_filter.mp hp).2.1) hne
    linarith
  rw [hsum,hm]
  rcases (by omega : pos.card = 0 ∨ pos.card = 1 ∨ pos.card = 2) with h | h | h
  · rw [card_eq_zero.mp h]
    norm_num [hinge]
  · obtain ⟨p,he⟩ := card_eq_one.mp h
    have hh := (hw p (hsub (he ▸ mem_singleton_self p))).2
    rw [he,show ({p}:Finset α) = insert p ∅ by rfl, mean_insert (notMem_empty _)]
    simp [hinge,max_eq_right (by linarith : w p-1 ≤ 0)]
  · obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp h
    have pp := (hw p (hsub (he ▸ mem_insert_self ..))).2
    have qq := (hw q (hsub (he ▸ mem_insert_of_mem (mem_singleton_self ..)))).2
    rw [he,mean_insert (by simp [hpq]),show ({q}:Finset α) = insert q ∅ by rfl,
      mean_insert (notMem_empty _),mean_insert (notMem_empty _)]
    simp only [mean_empty,zero_add,add_comm (w q)]
    have hz : hinge 0 = 0 := by norm_num [hinge]
    rw [hz,show hinge (w p) = 0 by simp [hinge,max_eq_right (by linarith : w p-1 ≤ 0)],
      show hinge (w q) = 0 by simp [hinge,max_eq_right (by linarith : w q-1 ≤ 0)]]
    ring_nf
    simp [hpq]

theorem mean_small (T : Finset α) (w : α → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1)
    (hs : (∑ i ∈ T, w i) ≤ 2) : 4 * mean T w hinge ≤ hinge (∑ i ∈ T, w i) := by
  classical
  let interior (w : α → ℝ) := T.filter (fun i ↦ 0 < w i ∧ w i < 1)
  suffices H : ∀ k, ∀ v : α → ℝ, (∀ i ∈ T, 0 ≤ v i ∧ v i ≤ 1) → (∑ i ∈ T, v i) ≤ 2 →
      (interior v).card = k → 4 * mean T v hinge ≤ hinge (∑ i ∈ T, v i) by
    exact H _ w hw hs rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hv hs hc
    by_cases hsmall : (interior v).card ≤ 1
    · exact unit_case T v hv hs hsmall
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (Nat.lt_of_not_ge hsmall)
    have pair : ∃ p ∈ interior v, ∃ q ∈ interior v, p ≠ q ∧ v p ≤ v q := by
      rcases le_total (v a) (v b) with h|h
      · exact ⟨a,ha,b,hb,hab,h⟩
      · exact ⟨b,hb,a,ha,hab.symm,h⟩
    obtain ⟨p,hp,q,hq,hpq,hvpq⟩ := pair
    obtain ⟨hpT,hp0,hp1⟩ := mem_filter.mp hp
    obtain ⟨hqT,hq0,hq1⟩ := mem_filter.mp hq
    let u (i : α) := if i=p then max (v p+v q-1) 0 else if i=q then min 1 (v p+v q) else v i
    have up : u p = max (v p+v q-1) 0 := by simp [u]
    have uq : u q = min 1 (v p+v q) := by simp [u,hpq.symm]
    have hu : ∀ i ∈ T, 0 ≤ u i ∧ u i ≤ 1 := by
      intro i hi
      by_cases h : i=p
      · rw [h,up]
        grind
      by_cases h' : i=q
      · rw [h',uq]
        grind
      simpa [u,h,h'] using hv i hi
    have hsub : interior u ⊆ interior v := by
      intro i hi
      rcases eq_or_ne i p with rfl | hh
      · exact hp
      rcases eq_or_ne i q with rfl | hh'
      · exact hq
      simpa [interior,u,hh,hh'] using hi
    have hneq : interior u ≠ interior v := by
      intro eq
      have ha' := (mem_filter.mp (eq.symm ▸ hp : p ∈ interior u)).2.1
      have hb' := (mem_filter.mp (eq.symm ▸ hq : q ∈ interior u)).2.2
      rw [up] at ha'
      rw [uq] at hb'
      grind
    have smaller := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩)
    have sum_eq : (∑ i ∈ T, u i) = ∑ i ∈ T, v i := by
      let U := (T.erase p).erase q
      have hq' : q ∈ T.erase p := mem_erase.mpr ⟨hpq.symm,hqT⟩
      have hpn : p ∉ insert q U := by simp [U,hpq]
      have hqn : q ∉ U := by simp [U]
      have he : insert p (insert q U) = T := by rw [show insert q U = T.erase p by
        exact insert_erase hq',insert_erase hpT]
      have rest : (∑ i ∈ U, u i) = ∑ i ∈ U, v i := sum_congr rfl fun i hi ↦ by
        obtain ⟨hn,hi'⟩ := mem_erase.mp hi
        simp [u,hn,(mem_erase.mp hi').1]
      rw [←he,sum_insert hpn,sum_insert hpn,sum_insert hqn,sum_insert hqn,rest,up,uq]
      grind
    have growth := mean_compress T v hpT hqT hpq hp0.le hvpq hq1.le
    have bound := ih _ (hc ▸ smaller) u hu (sum_eq ▸ hs) rfl
    rw [sum_eq] at bound
    change mean T v hinge ≤ mean T u hinge at growth
    linarith

/-- The loss from retaining independent fair levels with weights at most one. -/
theorem sharp_chord (T : Finset α) (w : α → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1) :
    min 1 (hinge (∑ i ∈ T, w i)) ≤
      2 * (hinge (∑ i ∈ T, w i) - 2 * mean T w hinge) := by
  by_cases hs : (∑ i ∈ T, w i) ≤ 2
  · have h := mean_small T w hw hs
    exact (min_le_right ..).trans (by linarith)
  set W := ∑ i ∈ T, w i
  have hW : 2 < W := lt_of_not_ge hs
  let c := 2/W
  have hc : 0 ≤ c := div_nonneg (by norm_num) (by linarith)
  have hu : c ≤ 1 := (div_le_one (by linarith)).mpr hW.le
  have hcW : c*W=2 := div_mul_cancel₀ _ (by linarith : W ≠ 0)
  have hp (i) (hi : i ∈ T) : 0 ≤ c*w i ∧ c*w i ≤ 1 :=
    ⟨mul_nonneg hc (hw i hi).1,(mul_le_mul_of_nonneg_right hu (hw i hi).1).trans (by simpa using (hw i hi).2)⟩
  have hsum : (∑ i ∈ T, c*w i) = 2 := by simpa only [←mul_sum] using hcW
  have hsmall := mean_small T (fun i ↦ c*w i) hp hsum.le
  rw [hsum,show hinge 2 = 1 by norm_num [hinge]] at hsmall
  have comp (V : Finset α) (hV : V ⊆ T) :
      hinge (∑ i ∈ V, w i) ≤ hinge (∑ i ∈ V, c*w i) + (1-c)*(∑ i ∈ V, w i) := by
    rw [←mul_sum]
    have hnon : 0 ≤ ∑ i ∈ V, w i := sum_nonneg fun i hi ↦ (hw i (hV hi)).1
    have diff := mul_nonneg (sub_nonneg.mpr hu) hnon
    unfold hinge
    grind
  have hm : mean T w hinge ≤ mean T (fun i ↦ c*w i) hinge + (1-c)*(W/2) := by
    have ma := mean_affine T w 0
    simp only [add_zero] at ma
    rw [show W/2 = mean T w id by exact ma.symm]
    unfold mean
    rw [show (1-c)*((1/2:ℝ)^T.card * ∑ V ∈ T.powerset, id (∑ i ∈ V, w i)) =
        (1/2:ℝ)^T.card * ∑ V ∈ T.powerset, (1-c) * ∑ i ∈ V, w i by
      simp only [id_eq,←mul_sum]; ring, ←mul_add, ←sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun V hV ↦ comp V (mem_powerset.mp hV)) (by positivity)
  have hz : hinge W = W-1 := max_eq_left (by linarith)
  rw [hz,min_eq_left (by linarith)]
  nlinarith only [hm,hsmall,hcW]

end ErdosSuranyi708.FairEnvelope
