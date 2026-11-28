module

public import conjectures.ErdosSuranyi708.Pointwise.SieveCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset

/-- The upper discrepancy saves more mass after the first two primes. -/
noncomputable def gap (y L : ℕ) : ℝ :=
  if 3 ≤ y ∧ 8 ≤ L then 2 else if 2 ≤ y ∧ 2 ≤ L then 3/2 else 1

noncomputable def discrepancy (S : Finset ℕ) (x L : ℕ) : ℝ :=
  mass (weight S) x L - mass (weight S) 0 L

def Bounds (S : Finset ℕ) (y : ℕ) : Prop := ∀ x L, 0 < L →
  -reserve S y L ≤ discrepancy S x L ∧ discrepancy S x L ≤ reserve S y L - gap y L

private lemma gap_ge_one (y L : ℕ) : 1 ≤ gap y L := by
  unfold gap
  split_ifs <;> norm_num

noncomputable def excess (p y r : ℕ) : ℝ :=
  if r = 0 then 1 else if 3 ≤ y ∧ 8 ≤ r ∨ 2 ≤ y ∧ 2 ≤ r ∧ p ≤ r then 0 else 1/2

private lemma excess_le_one (p y r : ℕ) : excess p y r ≤ 1 := by
  unfold excess
  split_ifs <;> norm_num

private lemma excess_le_half (p y : ℕ) {r : ℕ} (hr : 0 < r) : excess p y r ≤ 1/2 := by
  simp only [excess, ne_of_gt hr, ite_false]
  split <;> norm_num

private lemma excess_step (p y r : ℕ) (hr : 0 < r) (hp : 0 < p) :
    (1 - gap y r + excess p y (r/p))/2 ≤ excess p y r := by
  have hu := excess_le_one p y (r/p)
  have hg := gap_ge_one y r
  by_cases hd : 3 ≤ y ∧ 8 ≤ r ∨ 2 ≤ y ∧ 2 ≤ r ∧ p ≤ r
  · rw [show excess p y r = 0 by simp [excess,hr.ne',hd]]
    rcases hd with h | ⟨hy,hr',hp'⟩
    · rw [show gap y r = 2 by simp [gap,h]]
      linarith
    · have hq := excess_le_half p y (Nat.div_pos hp' hp)
      have hg' : 3/2 ≤ gap y r := by
        simp only [gap,hy,hr',and_self,ite_true]
        split <;> norm_num
      linarith
  · rw [show excess p y r = 1/2 by simp [excess,hr.ne',hd]]
    linarith

/-- The quotients of an interval of r or r+1 sites again have one of two lengths. -/
lemma quotient_lengths (a r l : ℕ) {p : ℕ} (hp : 0 < p) (hl : l=r ∨ l=r+1) :
    (a+l)/p-a/p = r/p ∨ (a+l)/p-a/p = r/p+1 := by
  have hle : a/p+r/p ≤ (a+l)/p :=
    (Nat.div_add_div_le_add_div (x:=a) (y:=r) (z:=p)).trans (Nat.div_le_div_right (by omega))
  have ha : a < (a/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hr : r < (r/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have htot : a+l < (a/p+r/p+2)*p := by
    have he : (a/p+r/p+2)*p=(a/p+1)*p+(r/p+1)*p := by ring
    omega
  have hhi := (Nat.div_lt_iff_lt_mul hp).mpr htot
  clear htot ha hr hl
  generalize (a+l)/p = b at hle hhi ⊢
  generalize a/p = u at hle hhi ⊢
  generalize r/p = v at hle hhi ⊢
  omega

private lemma mass_with_endpoint {S : Finset ℕ} {a r l : ℕ} (hl : l=r ∨ l=r+1) :
    mass (weight S) a r ≤ mass (weight S) a l ∧
      mass (weight S) a l ≤ mass (weight S) a r + 1 := by
  obtain rfl | rfl := hl
  · exact ⟨le_rfl, by linarith⟩
  · rw [mass_add_one]
    have h₀ := weight_nonneg S (a+r+1)
    have h₁ := weight_le_one S (a+r+1)
    constructor <;> linarith

/-- Resolve every deeper p-power at once, retaining a possible final endpoint. -/
theorem loss_envelope {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ S)
    (hOld : Bounds S (p-1)) (r a l : ℕ) (hl : l=r ∨ l=r+1) :
    let E := mass (loss S p) a l - mass (loss S p) 0 r;
    -(reserve (insert p S) p r)/2 ≤ E ∧
      E ≤ reserve (insert p S) p r / 2 + excess p (p-1) r := by
  dsimp only
  induction r using Nat.strong_induction_on generalizing a l with
  | ind r ih =>
    by_cases hr : r=0
    · subst r
      rcases hl with rfl | rfl
      · simp [reserve, excess]
      · rw [mass_add_one, mass_zero, mass_zero]
        simp only [add_zero, zero_add, sub_zero, reserve, mass_zero, neg_zero, zero_div, excess,
          ite_true]
        exact loss_bounds hn _
    · have hrpos := Nat.pos_of_ne_zero hr
      have hlt := Nat.div_lt_self hrpos hp.one_lt
      obtain ⟨hlo,hhi⟩ := ih (r/p) hlt (a/p) ((a+l)/p-a/p) (quotient_lengths a r l hp.pos hl)
      obtain ⟨h₁,h₂⟩ := mass_with_endpoint (S:=S) (a:=a) hl
      obtain ⟨h₃,h₄⟩ := hOld a r hrpos
      unfold discrepancy at h₃ h₄
      have h₅ := excess_step p (p-1) r hrpos hp.pos
      rw [mass_loss hp hn a l, mass_loss hp hn 0 r, reserve_insert hp hn]
      simp only [Nat.zero_div, zero_add, tsub_zero]
      constructor <;> linarith

theorem loss_lower_credit {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ S)
    (hOld : Bounds S (p-1)) (r a l : ℕ) (hl : l=r ∨ l=r+1) :
    (reserve S (p-1) r + discrepancy S a r)/2 - reserve (insert p S) p r / 2 ≤
      mass (loss S p) a l - mass (loss S p) 0 r := by
  have hh := (loss_envelope hp hn hOld (r/p) (a/p) ((a+l)/p-a/p)
    (quotient_lengths a r l hp.pos hl)).1
  have hle := (mass_with_endpoint (S:=S) (a:=a) hl).1
  rw [mass_loss hp hn a l, mass_loss hp hn 0 r, reserve_insert hp hn]
  simp only [Nat.zero_div, zero_add, tsub_zero, discrepancy]
  linarith

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open Finset

private lemma smooth_one_only {y t : ℕ} (hy : y < 2) (ht : 0<t) : smooth y t ↔ t=1 := by
  refine ⟨fun h ↦ ?_, fun he ↦ by simp [he,smooth]⟩
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  have hl := h p (Nat.mem_primeFactors.mpr ⟨hp,hd,ht.ne'⟩)
  have := hp.two_le
  omega

lemma reserve_initial (S : Finset ℕ) {y L : ℕ} (hy : y<2) (hL : 0<L) : reserve S y L = 1 := by
  unfold reserve mass
  rw [sum_eq_single 1]
  · simp [smooth]
  · intro t ht hn
    simp [(smooth_one_only hy (mem_Ioc.mp ht).1).not.mpr hn]
  · exact fun hn ↦ False.elim (hn (mem_Ioc.mpr ⟨by decide,by omega⟩))

lemma reserve_one_le (S : Finset ℕ) (y : ℕ) {L : ℕ} (hL : 0<L) : 1 ≤ reserve S y L := by
  have he := single_le_sum (s:=window 0 L) (f:=fun t ↦ if smooth y t then weight S t else 0)
    (fun t _ ↦ by split <;> first | exact weight_nonneg _ _ | rfl)
    (show 1 ∈ window 0 L from mem_Ioc.mpr ⟨by decide,by omega⟩)
  simpa [smooth,reserve,mass] using he

lemma reserve_mono (S : Finset ℕ) {y z : ℕ} (hy : y ≤ z) (L : ℕ) :
    reserve S y L ≤ reserve S z L := by
  unfold reserve mass
  refine sum_le_sum fun t _ ↦ ?_
  by_cases h : smooth y t
  · have hh : smooth z t := fun p hp ↦ (h p hp).trans hy
    simp [h,hh]
  · simp only [h,ite_false]
    split <;> first | exact weight_nonneg _ _ | rfl

lemma reserve_inactive {S : Finset ℕ} {p L : ℕ} (hp : p.Prime) (hn : p ∉ S) (hL : p≤L) :
    reserve S (p-1) L + 1 ≤ reserve S p L := by
  let f := fun t ↦ (if smooth p t then weight S t else 0) -
    (if smooth (p-1) t then weight S t else 0)
  have hn₀ (t : ℕ) : 0 ≤ f t := by
    by_cases h : smooth (p-1) t
    · have hh : smooth p t := fun q hq ↦ (h q hq).trans (Nat.sub_le ..)
      simp [f,h,hh]
    · simp only [f,h,ite_false,sub_zero]
      split <;> first | exact weight_nonneg _ _ | rfl
  have hnot : ¬smooth (p-1) p := by
    intro h
    have h' := h p (by simp [hp.primeFactors])
    have := hp.pos
    omega
  have h₁ : weight S p = 1 := by simpa [hn] using (weight_prime_pow (S:=S) hp 1)
  have he := single_le_sum (s:=window 0 L) (f:=f) (fun t _ ↦ hn₀ t)
    (show p∈window 0 L from mem_Ioc.mpr ⟨hp.pos,by omega⟩)
  have hp' : smooth p p := by simp [smooth,hp.primeFactors]
  simp only [f,hp',hnot,ite_true,ite_false,sub_zero,h₁,sum_sub_distrib] at he
  unfold reserve mass
  linarith

@[simp] lemma discrepancy_empty (x L : ℕ) : discrepancy ∅ x L = 0 := by
  simp [discrepancy,mass,window]

private lemma empty_loss_discrepancy (p : ℕ) (hp : p.Prime) (r a l : ℕ) (hl : l=r ∨ l=r+1) :
    0 ≤ mass (loss ∅ p) a l - mass (loss ∅ p) 0 r ∧
      mass (loss ∅ p) a l - mass (loss ∅ p) 0 r ≤ 1 := by
  induction r using Nat.strong_induction_on generalizing a l with
  | ind r ih =>
    by_cases hr : r=0
    · subst r
      rcases hl with rfl | rfl
      · simp
      · rw [mass_add_one,mass_zero,mass_zero]
        simpa using loss_bounds (S:=∅) (p:=p) (by simp) (a+1)
    · obtain ⟨h₁,h₂⟩ := ih (r/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hr) hp.one_lt)
        (a/p) ((a+l)/p-a/p) (quotient_lengths a r l hp.pos hl)
      rw [mass_loss hp (by simp) a l, mass_loss hp (by simp) 0 r]
      simp only [Nat.zero_div,zero_add,tsub_zero]
      have hh (u v : ℕ) : mass (weight ∅) u v = v := by simp [mass,window]
      rw [hh,hh]
      rcases hl with rfl | rfl <;> push_cast <;> constructor <;> linarith

lemma discrepancy_singleton {p : ℕ} (hp : p.Prime) (x L : ℕ) :
    -1 ≤ discrepancy {p} x L ∧ discrepancy {p} x L ≤ 0 := by
  have he := empty_loss_discrepancy p hp (L/p) (x/p) ((x+L)/p-x/p)
    (quotient_lengths x L L hp.pos (Or.inl rfl))
  have hh : mass (weight ∅) x L = mass (weight ∅) 0 L := by simp [mass,window]
  unfold discrepancy
  rw [show ({p}:Finset ℕ) = insert p ∅ by rfl, mass_insert hp (by simp),mass_insert hp (by simp)]
  simp only [Nat.zero_div,zero_add,tsub_zero,hh]
  constructor <;> linarith

lemma set_at_two {S : Finset ℕ} (hS : ∀ q∈S, q.Prime ∧ q≤2) : S=∅ ∨ S={2} := by
  by_cases h : 2∈S
  · right
    exact Subset.antisymm (fun p hp ↦ mem_singleton.mpr (by have hh := hS p hp; have := hh.1.two_le; omega))
      (singleton_subset_iff.mpr h)
  · left
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hp,hle⟩ := hS q hq
    exact h ((le_antisymm hle hp.two_le) ▸ hq)

lemma two_discrepancy {S : Finset ℕ} (hS : ∀ q∈S, q.Prime ∧ q≤2) (a L : ℕ) :
    -1 ≤ discrepancy S a L ∧ discrepancy S a L ≤ 0 := by
  rcases set_at_two hS with rfl | rfl
  · simp
  · exact discrepancy_singleton Nat.prime_two a L

/-- The first powers of two give an explicit lower bound for the smooth reserve. -/
private lemma two_powers (S : Finset ℕ) (k L : ℕ) (hL : 2^k ≤ L) :
    (∑ j ∈ range (k+1), (1/2:ℝ)^j) ≤ reserve S 2 L := by
  let f := fun t ↦ if smooth 2 t then weight S t else 0
  let T := (range (k+1)).image (fun j ↦ 2^j)
  have hT : T ⊆ window 0 L := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    refine mem_Ioc.mpr ⟨by positivity, ?_⟩
    have hl := Nat.le_of_lt_succ (mem_range.mp hj)
    simpa using (Nat.pow_le_pow_right (by decide:0<2) hl).trans hL
  have hh : (∑ t ∈ T, f t) ≤ reserve S 2 L :=
    sum_le_sum_of_subset_of_nonneg hT (fun t _ _ ↦ by dsimp only [f]; split <;> first | exact weight_nonneg _ _ | rfl)
  change (∑ t ∈ (range (k+1)).image (fun j ↦ 2^j), f t) ≤ _ at hh
  rw [sum_image (by intro i _ j _ hij; exact Nat.pow_right_injective (by decide : 1 < 2) hij)] at hh
  refine le_trans (sum_le_sum fun j _ ↦ ?_) hh
  have hs : smooth 2 (2^j) := by
    intro p hp
    by_cases hj : j=0
    · simp [hj] at hp
    · simp [Nat.primeFactors_pow _ hj, Nat.prime_two.primeFactors] at hp
      omega
  simp only [f,hs,ite_true,weight_prime_pow Nat.prime_two]
  split <;> first | rfl | exact pow_le_one₀ (by norm_num) (by norm_num)

lemma reserve_two (S : Finset ℕ) {L : ℕ} (hL : 2≤L) : 3/2 ≤ reserve S 2 L := by
  have h := two_powers S 1 L (by simpa using hL)
  norm_num [sum_range_succ] at h ⊢
  exact h

lemma reserve_eight (S : Finset ℕ) {L : ℕ} (hL : 8≤L) : 15/8 ≤ reserve S 2 L := by
  have h := two_powers S 3 L (by simpa using hL)
  norm_num [sum_range_succ] at h ⊢
  exact h

lemma initial_bounds {S : Finset ℕ} {y : ℕ} (hy : y≤2) (hS : ∀ q∈S, q.Prime ∧ q≤y) : Bounds S y := by
  intro a L hL
  obtain ⟨h₁,h₂⟩ := two_discrepancy (fun q hq ↦ ⟨(hS q hq).1,(hS q hq).2.trans hy⟩) a L
  have h₃ := reserve_one_le S y hL
  refine ⟨by linarith, ?_⟩
  by_cases hh : 2 ≤ y ∧ 2 ≤ L
  · have eh : y = 2 := by omega
    subst y
    have hr := reserve_two S hh.2
    have hg : gap 2 L = 3/2 := by simp [gap,hh]
    rw [hg]
    linarith
  · have hg : gap y L = 1 := by simp [gap,hh,show ¬ (3 ≤ y ∧ 8 ≤ L) by omega]
    rw [hg]
    linarith

end ErdosSuranyi708.GeometricSieve
