module

public import conjectures.BajnokRestrictedMinimum.Family
import Mathlib.Tactic.Ring

@[expose] public section
namespace BajnokRestrictedMinimum
open BajnokRestrictedInverse

/-- Each winning parameter pair supplies a set with the stated sum count. -/
theorem winningLift_witness {n t : ℕ} (h : WinningLift n t) :
    ∃ A : Finset (ZMod n), A.card=t+1 ∧ (restricted 2 A).card=2*t-2 ∧
      (restricted 2 A).card < prediction n (t+1) := by
  obtain ⟨⟨s,b,r,q,hs,he,ho,hb,hr,hq,rfl,rfl⟩,hwin⟩ := h
  obtain ⟨A,ha,hsum,_⟩ := halfSetFamily s b r q hs he ho hb hr hq
  exact ⟨A,ha,hsum,hsum ▸ hwin⟩

/-- The lift bounds the global restricted minimum one below the exact prediction. -/
theorem winningLift_counts {n t : ℕ} (h : WinningLift n t) :
    restrictedMinimum n (t+1) ≤ 2*t-2 ∧ prediction n (t+1)=2*t-1 := by
  obtain ⟨A,ha,hsum,hwin⟩ := winningLift_witness h
  have line : prediction n (t+1)≤2*t-1 := by unfold prediction; split <;> omega
  rw [hsum] at hwin
  exact ⟨(minimum_le_of_set ha).trans hsum.le,by omega⟩

theorem liftClassification : LiftClassification := by
  intro n t ht
  constructor
  · rintro ⟨⟨s,b,r,q,hs,he,ho,hb,hr,hq,hn,hts⟩,hwin⟩
    let k := 2*r*b+1
    let N := s*(b*q)
    let g := t.gcd N
    have hn' : n=2*N := by rw [hn]; dsimp [N]; ring
    have hts' : t=s*k := by rw [hts]; exact Nat.mul_comm ..
    have hkg : t/g ∣ k := by
      have hg : g=s*(k.gcd (b*q)) := by dsimp [g,N]; rw [hts',Nat.gcd_mul_left]
      rw [hg,hts',Nat.mul_div_mul_left _ _ hs]
      exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
    have hsg : s∣g := Nat.dvd_gcd (hts' ▸ dvd_mul_right ..) (dvd_mul_right ..)
    obtain ⟨d,hd,hodd,hdv⟩ := ho
    have hst : s∣t := hts' ▸ dvd_mul_right ..
    have hkodd : Odd k := ⟨r*b,by dsimp [k]; ring⟩
    have hko := hkodd.of_dvd_nat hkg
    have hmin : 2≤t := by
      have hk : 3≤k := by dsimp [k]; rw [Nat.mul_assoc]; have := Nat.mul_pos hr hb; omega
      have := Nat.mul_le_mul_right k hs
      rw [Nat.one_mul,←hts'] at this
      omega
    have hw := (shortfall_iff ht hmin (hn' ▸ dvd_mul_right ..) (he.trans hst)
      ⟨d,hd,hodd,hdv.trans hst⟩).mp hwin
    refine ⟨N,hn',he.trans hsg,⟨d,hd,hodd,hdv.trans hsg⟩,hko,?_,hw.2⟩
    by_contra! low
    obtain ⟨v,hv⟩ := hko
    change t/g<3 at low
    have hone : t/g=1 := (show ∀ x v : ℕ, x<3 → x=2*v+1 → x=1 by omega) _ v low hv
    have eq := Nat.div_mul_cancel (Nat.gcd_dvd_left t N)
    change t/g*g=t at eq
    rw [hone,Nat.one_mul] at eq
    exact hw.1 (hn' ▸ Nat.mul_dvd_mul_left 2 (eq ▸ Nat.gcd_dvd_right t N))
  · rintro ⟨N,rfl,hE,hO,hOdd,hK,hdiv⟩
    let g := t.gcd N
    let k := t/g
    let q := N/g
    have hg : 0<g := Nat.gcd_pos_of_pos_right _ (by omega)
    have htk : g*k=t := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hnq : g*q=N := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
    have cop : k.Coprime q := Nat.coprime_div_gcd_div_gcd hg
    have hkn : ¬k∣q := fun h ↦ (show k≠1 by dsimp [k,g]; omega) (cop.eq_one_of_dvd h)
    have hsize := hdiv (2*N) (dvd_refl _)
    rw [Nat.mod_eq_of_lt ht] at hsize
    have hkq : k≤q := Nat.div_le_div_right (by omega : t≤N)
    obtain ⟨r,hr⟩ := hOdd
    change k=2*r+1 at hr
    have hrpos : 0<r := by change 3≤k at hK; omega
    have hnot : ¬2*t∣2*N := by
      rw [Nat.mul_dvd_mul_iff_left (by decide),←htk,←hnq,Nat.mul_dvd_mul_iff_left hg]
      exact hkn
    have hgt : g∣t := Nat.gcd_dvd_left ..
    obtain ⟨d,hd,hdo,hdg⟩ := hO
    have hmin : 2≤t := (by omega : 2≤d).trans <| Nat.le_of_dvd
      (htk ▸ Nat.mul_pos hg (show 0<k by omega)) (hdg.trans hgt)
    refine ⟨⟨g,1,r,q,hg,hE,⟨d,hd,hdo,hdg⟩,by decide,hrpos,by omega,?_,?_⟩,
      (shortfall_iff ht hmin (dvd_mul_right ..) (hE.trans hgt)
        ⟨d,hd,hdo,hdg.trans hgt⟩).mpr ⟨hnot,hdiv⟩⟩
    · rw [←hnq]; ring
    · rw [Nat.mul_one,←hr,←htk,Nat.mul_comm]

private def smallObstruction (N t : ℕ) : Prop :=
  let g := t.gcd N
  2∣g → Odd (t/g) → 3≤t/g → (∃ d∈Finset.range (g+1), 3≤d ∧ Odd d ∧ d∣g) →
    ∃ d∈Finset.range (2*N+1), d∣2*N ∧ d+1<2*(t%d)

private instance (N t : ℕ) : Decidable (smallObstruction N t) := by
  unfold smallObstruction
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem small_moduli : ∀ N : Fin 222, ∀ t : Fin (N.val+1),
    smallObstruction N.val t.val := by decide +kernel

/-- The order 444 of the original example is the least possible for this family. -/
theorem modulus_lower {n t : ℕ} (ht : t<n) (h : WinningLift n t) : 444≤n := by
  obtain ⟨N,rfl,he,⟨a,ha,hao,had⟩,hk,hk',hdiv⟩ := (liftClassification n t ht).mp h
  by_contra! hn
  have hsize := hdiv (2*N) (dvd_refl _)
  rw [Nat.mod_eq_of_lt ht] at hsize
  have hg : 0<t.gcd N := Nat.gcd_pos_of_pos_right _ (by omega)
  have hbound := Nat.le_of_dvd hg had
  have certificate := small_moduli ⟨N,by omega⟩ ⟨t,by change t<N+1; omega⟩
  change smallObstruction N t at certificate
  obtain ⟨d,_,hd,hbad⟩ := certificate he hk hk'
    ⟨a,Finset.mem_range.mpr (by omega),ha,hao,had⟩
  exact (hdiv d hd).not_gt hbad

end BajnokRestrictedMinimum
