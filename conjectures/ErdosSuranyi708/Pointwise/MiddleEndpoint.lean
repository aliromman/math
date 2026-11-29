module

public import conjectures.ErdosSuranyi708.Pointwise.MiddleBudget
public import conjectures.ErdosSuranyi708.Pointwise.Parity


/-! The last cofactor comparison for lengths from 9216 up to 9,000,000. -/

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset Real

private theorem scalar_band {L k : ℕ} {z U N : ℝ} (hz : 0<z) (hN : 0<N) (hL : N≤L)
    (hQ : (oddUnits L (L/3):ℝ)+0.08*z*roughBase L ≤ (1.241+0.121*z)*L)
    (hV : roughBase L*z ≤ U*L) (hcoeff : 0≤(3/2)*(2:ℝ)^k-0.08*z)
    (hpoly : ((3/2)*(2:ℝ)^k-0.08*z)*U ≤
      z*(((k:ℝ)+1)*(8/9-164/N)-1.241-0.121*z)) :
    (3/2)*(2:ℝ)^k*roughBase L+(oddUnits L (L/3):ℝ)+
      2*((k:ℝ)+1)*((L/3).primeCounting+1) ≤ ((k:ℝ)+1)*L := by
  have hP := count_from_theta (L/3)
  have hM : ((L/3:ℕ):ℝ)*3 ≤ L := by exact_mod_cast Nat.div_mul_le_self L 3
  have hr : 164 ≤ (164/N)*L := by
    have h := mul_le_mul_of_nonneg_left hL (by positivity : 0≤164/N)
    rwa [div_mul_cancel₀ _ hN.ne'] at h
  have hpi : 2*(((L/3).primeCounting:ℝ)+1) ≤ (1/9+164/N)*L := by linarith only [hP,hM,hr]
  have hc := mul_le_mul_of_nonneg_left hV hcoeff
  have hp := mul_le_mul_of_nonneg_right hpoly (Nat.cast_nonneg (α:=ℝ) L)
  have hq := mul_le_mul_of_nonneg_left hQ hz.le
  have hpp := mul_le_mul_of_nonneg_right hpi (show 0≤((k:ℝ)+1)*z by positivity)
  apply le_of_mul_le_mul_left (a:=z) _ hz
  linarith only [hc,hp,hq,hpp]

private theorem middle_scalar {L : ℕ} (hl : 9216≤L) (hu : L<9000000) :
    ∃ k ∈ ({3,4}:Finset ℕ), (3/2)*(2:ℝ)^k*roughBase L+(oddUnits L (L/3):ℝ)+
      2*((k:ℝ)+1)*((L/3).primeCounting+1) ≤ ((k:ℝ)+1)*L := by
  let m := L/3
  let z := log (m:ℝ)
  have hp : (0:ℝ)<m := by exact_mod_cast (show 0<m by dsimp [m]; omega)
  have hlp : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hloglo (a : ℕ) (h : 2^a ≤ m) : (a:ℝ)*log 2 ≤ z := by
    have hi := log_le_log (by positivity : (0:ℝ)<2^a) (show (2:ℝ)^a ≤ m by exact_mod_cast h)
    simpa only [log_pow] using hi
  have hloghi (a : ℕ) (h : m≤2^a) : z ≤ (a:ℝ)*log 2 := by
    have hi := log_le_log hp (show (m:ℝ) ≤ 2^a by exact_mod_cast h)
    simpa only [log_pow] using hi
  have hlen (a : ℕ) (h : L≤2^a) : log (L:ℝ) ≤ (a:ℝ)*log 2 := by
    have hi := log_le_log hlp (show (L:ℝ) ≤ 2^a by exact_mod_cast h)
    simpa only [log_pow] using hi
  have hv := source_kernel (L:=L) (by omega)
  change roughBase L*z ≤ _ at hv
  have hQ := normalized_budget hl hu.le
  change _+0.08*z*_ ≤ _ at hQ
  by_cases low : L<49152
  · refine ⟨3,by decide,?_⟩
    have hzl : 8 ≤ z := by
      have h₁ : (2:ℝ)^231 ≤ (m:ℝ)^20 := by
        exact_mod_cast (show (2:ℕ)^231 ≤ m^20 from (by decide : (2:ℕ)^231 ≤ 3072^20).trans
          (Nat.pow_le_pow_left (show 3072≤m by dsimp [m]; omega) _))
      have h₂ := log_le_log (by positivity) h₁
      rw [log_pow,log_pow] at h₂
      norm_num1 at h₂
      dsimp only [z]
      linarith [log_two_gt_d9]
    have hzh := hloghi 14 (by dsimp [m]; omega)
    have hlog := hlen 16 (by omega)
    norm_num1 at hzh hlog
    have hz' : z≤9.71 := by linarith [log_two_lt_d9]
    have hlog' : log (L:ℝ)≤11.1 := by linarith [log_two_lt_d9]
    have hR : (9216:ℝ)≤L := by exact_mod_cast hl
    apply scalar_band (N:=9216) (U:=0.885) (by linarith) (by norm_num) hR hQ
    · linarith only [hv,hlog',hR]
    · norm_num; linarith
    · norm_num
      nlinarith only [mul_nonneg (show 0≤z-8 by linarith) (show 0≤9.71-z by linarith),hzl,hz']
  by_cases mid : L<786432
  · refine ⟨3,by decide,?_⟩
    have hlo := hloglo 14 (by dsimp [m]; omega)
    have hhi := hloghi 18 (by dsimp [m]; omega)
    have hlog := hlen 20 (by omega)
    norm_num1 at hlo hhi hlog
    have hz₁ : 9.70 ≤ z := by linarith [log_two_gt_d9]
    have hz₂ : z ≤ 12.48 := by linarith [log_two_lt_d9]
    have hlog' : log (L:ℝ)≤14 := by linarith [log_two_lt_d9]
    have hR : (49152:ℝ)≤L := by exact_mod_cast (by omega : 49152≤L)
    apply scalar_band (N:=49152) (U:=0.870) (by linarith) (by norm_num) hR hQ
    · linarith only [hv,hlog',hR]
    · norm_num; linarith
    · norm_num
      nlinarith only [mul_nonneg (show 0≤z-9.70 by linarith) (show 0≤12.48-z by linarith),hz₁,hz₂]
  · refine ⟨4,by decide,?_⟩
    have hlo := hloglo 18 (by dsimp [m]; omega)
    have hhi := hloghi 22 (by dsimp [m]; omega)
    have hlog := hlen 24 (by omega)
    norm_num1 at hlo hhi hlog
    have hz₁ : 12.47≤z := by linarith [log_two_gt_d9]
    have hz₂ : z≤15.26 := by linarith [log_two_lt_d9]
    have hlog' : log (L:ℝ)≤17 := by linarith [log_two_lt_d9]
    have hR : (786432:ℝ)≤L := by exact_mod_cast (by omega : 786432≤L)
    apply scalar_band (N:=786432) (U:=0.866) (by linarith) (by norm_num) hR hQ
    · linarith only [hv,hlog',hR]
    · norm_num; linarith
    · norm_num
      nlinarith only [mul_nonneg (show 0≤z-12.47 by linarith) (show 0≤15.26-z by linarith),hz₁,hz₂]

/-- The integer supporting lines at three and four suffice throughout the middle range. -/
theorem middle_window (S : Finset ℕ) (y x L : ℕ)
    (hS : ∀ p∈S, p.Prime ∧ p≤y) (hp : y.Prime) (hy : y≤L) (h₃ : L<3*y)
    (hl : 9216≤L) (hu : L<9000000) :
    (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  let m := L/3
  let D : ℝ := ((y.primeCounting-m.primeCounting:ℕ):ℝ)
  let V : ℝ := ((L.primeCounting-y.primeCounting:ℕ):ℝ) + (if 2∈S then
    (((L/2).primeCounting-y.primeCounting:ℕ):ℝ)/2 else (((L/2).primeCounting-y.primeCounting:ℕ):ℝ))
  have hmy : m≤y := by dsimp [m]; omega
  have he : ((L.primeCounting-y.primeCounting:ℕ):ℝ)+D =
      ((L.primeCounting-m.primeCounting:ℕ):ℝ) := by
    have ha := Nat.monotone_primeCounting hy
    have hb := Nat.monotone_primeCounting hmy
    dsimp only [D]
    exact_mod_cast (show L.primeCounting-y.primeCounting+(y.primeCounting-m.primeCounting)=
      L.primeCounting-m.primeCounting by omega)
  have hb : (((L/2).primeCounting-y.primeCounting:ℕ):ℝ) ≤ (((L/2).primeCounting-m.primeCounting:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_left (Nat.monotone_primeCounting hmy) _)
  have ha : (((L/2).primeCounting-m.primeCounting:ℕ):ℝ) ≤ ((L.primeCounting-m.primeCounting:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.div_le_self ..)) _)
  let c : ℝ := if 2∈S then 2/3 else 1
  have hV : V+D ≤ c*(3/2)*roughBase L := by
    dsimp only [c,V,roughBase,m] at *
    split <;> linarith only [he,hb,ha,show (0:ℝ)≤((L.primeCounting-(L/3).primeCounting:ℕ):ℝ) by positivity]
  obtain ⟨k,hk,hscalar⟩ := middle_scalar hl hu
  have hkc : (k:ℝ)+4 ≤ (2:ℝ)^k := by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl <;> norm_num
  have hD : 0≤D := by dsimp [D]; positivity
  have hP := parity_budget S x L y k hmy hS (by omega)
  change c*_ ≤ _ + _*D at hP
  push_cast at hP
  have hcost := mul_le_mul_of_nonneg_right hkc hD
  have hpaid := mul_le_mul_of_nonneg_left hscalar (show 0≤c by dsimp [c]; split <;> norm_num)
  have htarget := mul_le_mul_of_nonneg_left hV (by positivity : 0≤(2:ℝ)^k)
  rw [show (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) = V from
    rough_sum S y L hp.two_le h₃ (fun p h ↦ (hS p h).2)]
  change V ≤ _
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^k) _ (by positivity)
  linarith only [hcost,hpaid,htarget,hP]

end ErdosSuranyi708.GeometricSieve
