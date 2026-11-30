module

public import conjectures.BajnokRestrictedMinimum.Pairs
public import conjectures.BajnokRestrictedMinimum.Witness
import Mathlib.Tactic.FinCases

@[expose] public section
namespace BajnokRestrictedMinimum
open Finset BajnokRestrictedInverse

/-- Bajnok's C₁ in the coordinates used in the original example. -/
theorem seven_seed : halfSet 2 1 = ({0,1,4,5,6,9,10} : Finset (ZMod 12)) := by decide

theorem original_stack : stack 37 1 (halfSet 2 1)=witness := by decide

private def sevenTranslates : Finset (Finset (ZMod 12)) :=
  univ.image fun a : ZMod 12 ↦ (halfSet 2 1).image (a+·)

private def capBound (C : Finset (ZMod 12)) : Prop :=
  if C.card=7 then 10≤(restricted 2 C).card ∧ ((restricted 2 C).card=10 ↔ C∈sevenTranslates) else
    2*C.card≤(restricted 2 C).card+3 ∨
      ∃ d∈range 13, d∣12 ∧ divisorValue (C.card-1) d≤(restricted 2 C).card

private instance (C : Finset (ZMod 12)) : Decidable (capBound C) := by
  unfold capBound
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cap_bound (C : Finset (ZMod 12)) : capBound C := by
  -- Fix four residues so each kernel check covers 256 subsets.
  let block : Finset (ZMod 12) := {0, 1, 2, 3}
  have check (D) (hD : D ∈ block.powerset) :
      ∀ E : (univ \ block).powerset, capBound (E.val ∪ D) := by
    dsimp only [block] at hD ⊢
    fin_cases hD <;> decide +kernel
  rw [← sdiff_union_inter C block]
  exact check _ (mem_powerset.mpr inter_subset_right)
    ⟨_, mem_powerset.mpr (sdiff_subset_sdiff_left block (subset_univ C))⟩

private theorem seven_criterion {r q : ℕ} (hr : 0<r) (hq : 2*r<q) :
    24*r+10 < prediction (12*q) (12*r+7) ↔
    ¬(2*r+1)∣q ∧ ∀ d, d∣12*q → 2*((12*r+6)%d)≤d+1 := by
  let t := 12*r+6
  have ho : ∃ d, 3≤d ∧ Odd d ∧ d∣t :=
    ⟨3,by decide,by decide,4*r+2,by dsimp [t]; omega⟩
  have h := shortfall_iff (by dsimp [t]; omega : t<12*q) (by dsimp [t]; omega)
    (by omega) (by dsimp [t]; omega) ho
  have ht : 2*t=12*(2*r+1) := by dsimp [t]; omega
  have div : 2*t∣12*q ↔ 2*r+1∣q := by rw [ht,Nat.mul_dvd_mul_iff_left (by decide)]
  rwa [div,show 2*t-2=24*r+10 by dsimp [t]; omega] at h

/-- Among all nonempty caps in the order-twelve subgroup, only seven-point caps
with ten restricted sums can give a strict improvement. -/
private theorem twelve_size_iff {r q : ℕ} (hr : 0<r) (hq : 2*r<q) {C : Finset (ZMod 12)}
    (hc : C.Nonempty) :
    (restricted 2 (stack q r C)).card < prediction (12*q) (r*12+C.card) ↔
      C.card=7 ∧ (restricted 2 C).card=10 ∧ ¬(2*r+1)∣q ∧
        ∀ d, d∣12*q → 2*((12*r+6)%d)≤d+1 := by
  rw [restricted_stack (by decide) hr (by omega) hc,card_stack hq]
  have hpos := hc.card_pos
  have hb : C.card≤12 := by simpa using C.card_le_univ
  have line : prediction (12*q) (r*12+C.card) ≤ 2*(r*12+C.card)-3 := by
    unfold prediction; split <;> omega
  have ord : prediction (12*q) (r*12+C.card) ≤ ordinaryMinimum (12*q) (r*12+C.card) := by
    unfold prediction; split <;> exact min_le_left ..
  have cert := cap_bound C
  by_cases h : C.card=7
  · have hl : 10≤(restricted 2 C).card := by
      simp only [capBound,h,ite_true] at cert
      exact cert.1
    rw [h,Nat.mul_comm r 12] at line ⊢
    simp only [true_and]
    constructor
    · intro hw
      have card : (restricted 2 C).card=10 := by omega
      exact ⟨card,(seven_criterion hr hq).mp (by omega)⟩
    · rintro ⟨hs,ha⟩
      have := (seven_criterion hr hq).mpr ha
      omega
  · simp only [h,false_and,iff_false]
    intro hw
    simp only [capBound,h,ite_false] at cert
    rcases cert with small|⟨d,_,hd,hcost⟩
    · omega
    · let t := r*12+(C.card-1)
      have ht : t<12*q := by dsimp [t]; omega
      have hval := (ordinary_ge_iff ht).mp le_rfl d (dvd_mul_of_dvd_left hd q)
      rw [show t+1=r*12+C.card by dsimp [t]; omega] at hval
      have hshift := divisorValue_shift (dvd_mul_of_dvd_right hd r) (C.card-1)
      change divisorValue t d=2*(r*12)+divisorValue (C.card-1) d at hshift
      omega

/-- All seven-point minimizers modulo twelve are translates of Bajnok's set. -/
theorem seven_minimizers {C : Finset (ZMod 12)} (hc : C.card=7) :
    (restricted 2 C).card=10 ↔ ∃ a : ZMod 12, C=(halfSet 2 1).image (a+·) := by
  have h := cap_bound C
  simp only [capBound,hc,ite_true] at h
  simpa [sevenTranslates,eq_comm] using h.2

theorem seven_minimum : restrictedMinimum 12 7=10 := by
  have hc : (halfSet 2 1).card=7 := card_halfSet (by decide) _
  have hs : (restricted 2 (halfSet 2 1)).card=10 := restricted_halfSet (by decide) (by decide)
  apply le_antisymm ((minimum_le_of_set hc).trans hs.le)
  refine le_csInf ⟨_,halfSet 2 1,hc,hs⟩ ?_
  rintro k ⟨C,hC,rfl⟩
  have h := cap_bound C
  simp only [capBound,hC,ite_true] at h
  exact h.1

/-- Exact classification of all winning order-twelve stacks, including the shape of the cap. -/
theorem twelve_cap_iff {r q : ℕ} (hr : 0<r) (hq : 2*r<q) {C : Finset (ZMod 12)}
    (hc : C.Nonempty) :
    (restricted 2 (stack q r C)).card < prediction (12*q) (r*12+C.card) ↔
      (∃ a : ZMod 12, C=(halfSet 2 1).image (a+·)) ∧ ¬(2*r+1)∣q ∧
        ∀ d, d∣12*q → 2*((12*r+6)%d)≤d+1 := by
  rw [twelve_size_iff hr hq hc]
  constructor
  · rintro ⟨hs,hw,h⟩
    exact ⟨(seven_minimizers hs).mp hw,h⟩
  · rintro ⟨ha,h⟩
    obtain ⟨a,eq⟩ := ha
    have hs : C.card=7 := by
      rw [eq,card_image_of_injective _ (add_right_injective a),card_halfSet (by decide)]
    exact ⟨hs,(seven_minimizers hs).mpr ⟨a,eq⟩,h⟩

private theorem small_prime_obstruction : ∀ p : Fin 37, p.val.Prime →
    3∣p.val ∨ ∃ d∈range 35, d∣12*p.val ∧ d+1<2*(18%d) := by decide +kernel

/-- The nineteen-point construction wins exactly for index q with least prime divisor at least 37. -/
theorem nineteen_iff {q : ℕ} (hq : 2<q) :
    (restricted 2 (stack q 1 (halfSet 2 1))).card=34 ∧
      (34 < prediction (12*q) 19 ↔ 37≤q.minFac) := by
  have hcard : (restricted 2 (halfSet 2 1)).card=10 := restricted_halfSet (by decide) (by decide)
  have hc : (halfSet 2 1).Nonempty := by rw [← card_pos,card_halfSet (by decide)]; decide
  constructor
  · rw [restricted_stack (by decide) (by decide) (by omega) hc,card_stack (by omega),hcard]
  change 24*1+10 < prediction (12*q) (12*1+7) ↔ _
  rw [seven_criterion (by decide) (by omega)]
  constructor
  · rintro ⟨h₃,hdiv⟩
    by_contra! h
    have hp := Nat.minFac_prime (by omega : q≠1)
    have hpd := Nat.minFac_dvd q
    rcases small_prime_obstruction ⟨q.minFac,h⟩ hp with hit|⟨d,_,hd,hbad⟩
    · exact h₃ (hit.trans hpd)
    · exact (hdiv d (hd.trans (Nat.mul_dvd_mul_left 12 hpd))).not_gt hbad
  · intro hp
    refine ⟨fun h ↦ ?_,rough_remainders (by decide) (by omega) (by decide) (by omega)⟩
    have := Nat.minFac_le_of_dvd (by decide : 2≤3) h
    omega

/-- In every winning ambient group for the original seed, the ordinary minimum is exactly 36. -/
theorem nineteen_ordinary {q : ℕ} (hq : 2<q) (hp : 37≤q.minFac) :
    ordinaryMinimum (12*q) 19=36 := by
  have hlt : 18<12*q := by omega
  apply Nat.le_antisymm
  · exact (ordinary_ge_iff hlt).mp le_rfl 12 (dvd_mul_right ..)
  · exact rough_ordinary_ge hlt (by decide) (by omega)

/-- The original nineteen-point example attains the least order of any winning lift. -/
theorem first_lift : WinningLift 444 18 := by
  refine ⟨⟨6,1,1,37,by decide,by decide,⟨3,by decide,by decide,by decide⟩,
    by decide,by decide,by decide,rfl,rfl⟩,?_⟩
  exact (nineteen_iff (q:=37) (by decide)).2.mpr (show Nat.Prime 37 by decide +kernel).minFac_eq.ge

end BajnokRestrictedMinimum
