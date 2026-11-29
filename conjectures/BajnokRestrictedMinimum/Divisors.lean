module

public import conjectures.BajnokRestrictedMinimum.Layers
import ExtendingPollardForTRepresentableSums.Kneser.Kneser

@[expose] public section
namespace BajnokRestrictedMinimum
open Finset
open scoped Pointwise

/-- The ordinary sumset candidate for a subgroup of order d and an input of size t+1. -/
def divisorValue (t d : ℕ) := (2*(t/d)+1)*d

theorem divisorValue_balance (t d : ℕ) : divisorValue t d+2*(t%d)=2*t+d := by
  have he := Nat.mod_add_div t d
  unfold divisorValue
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (t/d) d,Nat.one_mul]
  omega

theorem divisorValue_shift {a d : ℕ} (hd : d∣a) (t : ℕ) :
    divisorValue (a+t) d=2*a+divisorValue t d := by
  have h := divisorValue_balance (a+t) d
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.zero_add,Nat.mod_mod] at h
  have := divisorValue_balance t d
  omega

private theorem ordinary_le_divisor {n t d : ℕ} (hn : 0<n) (ht : t<n) (hd : d∣n) :
    ordinaryMinimum n (t+1) ≤ divisorValue t d := by
  obtain ⟨q,rfl⟩ := hd
  have hp : 0<d := Nat.pos_of_mul_pos_right hn
  let _ : NeZero d := ⟨hp.ne'⟩
  have hr : t/d<q := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm])
  have hm : t+1 ≤ (t/d+1)*d := by
    have := Nat.mod_add_div t d
    have := Nat.mod_lt t hp
    rw [Nat.add_mul,Nat.mul_comm (t/d),Nat.one_mul]
    omega
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq ((card_full (h:=d) (by omega : t/d+1≤q)) ▸ hm)
  have hsize : ordinaryMinimum (d*q) (t+1) ≤ (A+A).card :=
    csInf_le (OrderBot.bddBelow _) ⟨A,ha,rfl⟩
  exact hsize.trans ((card_le_card ((add_subset_add hA hA).trans (full_add_subset ..))).trans
    (card_full_le ..))

private theorem divisor_le_sumset {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {t : ℕ}
    (ha : A.card=t+1) : ∃ d, d∣n ∧ divisorValue t d ≤ (A+A).card := by
  let H := (A+A).addStab
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hH : H.Nonempty := (hA.add hA).addStab
  have hd : H.card∣n := by
    have h := card_addStab_dvd_card_add_addStab (univ : Finset (ZMod n)) (A+A)
    have he : (univ : Finset (ZMod n))+H=univ :=
      eq_univ_of_forall fun x ↦ mem_add.mpr
        ⟨x,mem_univ x,0,zero_mem_addStab.mpr (hA.add hA),add_zero x⟩
    change H.card∣(univ+H).card at h
    rwa [he,card_univ,ZMod.card] at h
  obtain ⟨k,hk⟩ := card_addStab_dvd_card_add_addStab A (A+A)
  have hc := card_le_card_add_right (s:=A) hH
  change A.card ≤ (A+H).card at hc
  change (A+H).card=H.card*k at hk
  have hp := hH.card_pos
  have htk : t/H.card<k := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; omega)
  have hscale := Nat.mul_le_mul_left H.card (show 2*(t/H.card)+2≤2*k by omega)
  have hkn := add_kneser A A
  change (A+H).card+(A+H).card≤(A+A).card+H.card at hkn
  rw [hk] at hkn
  refine ⟨H.card,hd,?_⟩
  unfold divisorValue
  rw [Nat.mul_comm (2*(_/_)+1)]
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_two] at hscale ⊢
  rw [Nat.mul_left_comm H.card 2] at hscale ⊢
  rw [Nat.mul_left_comm H.card 2 k] at hscale
  omega

/-- The Eliahou–Kervaire–Plagne divisor formula, in lower-bound form. -/
theorem ordinary_ge_iff {n t B : ℕ} (ht : t<n) :
    B ≤ ordinaryMinimum n (t+1) ↔ ∀ d, d∣n → B ≤ divisorValue t d := by
  have hn : 0<n := by omega
  let _ : NeZero n := ⟨hn.ne'⟩
  constructor
  · exact fun h d hd ↦ h.trans (ordinary_le_divisor hn ht hd)
  · intro h
    have hm : t+1≤(univ : Finset (ZMod n)).card := by simpa using ht
    obtain ⟨A,_,hA⟩ := exists_subset_card_eq hm
    refine le_csInf ⟨(A+A).card,A,hA,rfl⟩ ?_
    rintro k ⟨C,hC,rfl⟩
    obtain ⟨d,hd,hh⟩ := divisor_le_sumset hC
    exact (h d hd).trans hh

/-- A divisor lowers the ordinary minimum below 2t−1 exactly when its remainder is too large. -/
theorem ordinary_remainder_iff {n t : ℕ} (ht : t<n) :
    2*t-1 ≤ ordinaryMinimum n (t+1) ↔ ∀ d, d∣n → 2*(t%d)≤d+1 := by
  rw [ordinary_ge_iff ht]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  have := divisorValue_balance t d
  omega

end BajnokRestrictedMinimum
