module

public import conjectures.BajnokRestrictedMinimum.Family
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic.Ring

@[expose] public section
namespace BajnokRestrictedMinimum
open BajnokRestrictedInverse

private theorem square_divisors {p d : ℕ} (hp : p.Prime) (hd : d∣4*p^2) :
    d∣4*p ∨ p^2∣d := by
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · exact Or.inl (Nat.mul_dvd_mul ha (by simp))
  · exact Or.inl (Nat.mul_dvd_mul ha (by simp))
  · exact Or.inr (dvd_mul_left ..)

private theorem half_divisor (s r : ℕ) (hs : 0<s) :
    divisorValue ((2*r+1)*s) (2*s)=2*((2*r+1)*s) := by
  rw [show (2*r+1)*s=r*(2*s)+s by ring,divisorValue_shift (dvd_mul_left ..)]
  simp only [divisorValue,Nat.div_eq_of_lt (by omega : s<2*s)]
  ring

/-- For n = 4p² and m = 2p(2r+1)+1, the exact cutoff is 4(2r+1) ≤ p.
In this range the ordinary minimum is 2m−2. -/
theorem prime_square_family {p r : ℕ} (hp : p.Prime) (hodd : 3≤p) (hr : 0<r) (hq : 2*r<p) :
    let k := 2*r+1
    let t := k*(2*p)
    ∃ A : Finset (ZMod (4*p^2)), A.card=t+1 ∧
      (restricted 2 A).card=2*t-2 ∧
      ((restricted 2 A).card < prediction (4*p^2) (t+1) ↔ 4*k≤p) ∧
      (4*k≤p → ordinaryMinimum (4*p^2) (t+1)=2*t ∧ prediction (4*p^2) (t+1)=2*t-1) := by
  dsimp only
  let k := 2*r+1
  let t := k*(2*p)
  have hk : 3≤k := by dsimp [k]; omega
  have hkp : k≤p := by dsimp [k]; omega
  have hopen : Odd p := hp.odd_of_ne_two (by omega)
  have src := halfSetFamily (2*p) 1 r p (by omega) (dvd_mul_right ..)
    ⟨p,hodd,hopen,dvd_mul_left ..⟩ (by decide) hr hq
  dsimp only at src
  rw [Nat.mul_one (2*(2*p)),Nat.mul_one (2*r),show 2*(2*p)*p=4*p^2 by ring] at src
  obtain ⟨A,hA,hR,hcrit⟩ := src
  change (restricted 2 A).card<prediction (4*p^2) (t+1) ↔
    ¬k∣p ∧ ∀ d, d∣4*p^2 → 2*(t%d)≤d+1 at hcrit
  have ht : t=(2*k)*p := by dsimp [t]; ring
  have ht' : 2*t=(4*k)*p := by rw [ht]; ring
  have hpos : 0<p^2 := pow_pos hp.pos _
  have hh : 0<4*p^2 := by omega
  have hlt : t<4*p^2 := by
    have h := Nat.mul_le_mul_right p hkp
    rw [ht,Nat.mul_assoc,pow_two]
    have := Nat.mul_pos hp.pos hp.pos
    omega
  have dsmall : 4*p∣2*t := ⟨k,by rw [ht']; ring⟩
  have bounds (hwin : 4*k≤p) (d : ℕ) (hd : d∣4*p^2) : 2*(t%d)≤d := by
    have hdp := Nat.pos_of_dvd_of_pos hd hh
    rcases square_divisors hp hd with h|h
    · exact remainder_of_dvd_double hdp (h.trans dsmall)
    · have hsize := Nat.le_of_dvd hdp h
      have hmul := Nat.mul_le_mul_right p hwin
      rw [←ht',←pow_two] at hmul
      have := Nat.mod_le t d
      omega
  have floor_cancel {a b : ℕ} (hab : a*p≤b*p+1) : a≤b := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p (show b+1≤a by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  have criterion : (restricted 2 A).card<prediction (4*p^2) (t+1) ↔ 4*k≤p := by
    rw [hcrit]
    constructor
    · rintro ⟨hna,hdiv⟩
      have hkl : k<p := lt_of_le_of_ne hkp (fun he ↦ hna (he ▸ dvd_refl p))
      have h₁ : t<2*p^2 := by
        have h := Nat.mul_lt_mul_of_pos_right hkl hp.pos
        rw [ht,pow_two,Nat.mul_assoc]; omega
      have hh₁ := hdiv (2*p^2) ⟨2,by ring⟩
      rw [Nat.mod_eq_of_lt h₁,ht',pow_two,←Nat.mul_assoc 2 p p] at hh₁
      have hhalf := floor_cancel hh₁
      obtain ⟨i,hi⟩ := hopen
      have hstrict : 2*k<p := by omega
      have h₂ : t<p^2 := by rw [ht,pow_two]; exact Nat.mul_lt_mul_of_pos_right hstrict hp.pos
      have hh₂ := hdiv (p^2) (dvd_mul_left ..)
      rw [Nat.mod_eq_of_lt h₂,ht',pow_two] at hh₂
      exact floor_cancel hh₂
    · intro hw
      refine ⟨fun hd ↦ ?_,fun d hd ↦ (bounds hw d hd).trans (by omega)⟩
      rcases (Nat.dvd_prime hp).mp hd with hk₁|hk₂ <;> omega
  refine ⟨A,hA,hR,criterion,?_⟩
  intro hw
  have lower : 2*t≤ordinaryMinimum (4*p^2) (t+1) := by
    apply (ordinary_ge_iff hlt).mpr
    intro d hd
    have := bounds hw d hd
    have := divisorValue_balance t d
    omega
  have hper : 2*(2*p)∣4*p^2 := ⟨p,by ring⟩
  have upper := (ordinary_ge_iff hlt).mp le_rfl _ hper
  rw [show t=(2*r+1)*(2*p) from rfl,half_divisor (2*p) r (by omega)] at upper
  have hwin := criterion.mpr hw
  have ceiling : prediction (4*p^2) (t+1)≤2*t-1 := by unfold prediction; split <;> omega
  change (restricted 2 A).card=2*t-2 at hR
  change ordinaryMinimum (4*p^2) (t+1)=2*t ∧ prediction (4*p^2) (t+1)=2*t-1
  exact ⟨lower.antisymm' upper,by omega⟩

end BajnokRestrictedMinimum
