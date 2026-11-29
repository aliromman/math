module

public import conjectures.ErdosSuranyi708.Pointwise.ShortSieve
public import conjectures.ErdosSuranyi708.Pointwise.MiddleBudget
import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve.Short
open Finset

private theorem upper_mono (h : ℕ) : Monotone (upper h) := by
  induction h with
  | zero =>
    intro i j hij
    exact min_le_min (by omega) (by omega)
  | succ h ih =>
    intro i j hij
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega : i/2+i%2≤j/2+j%2))
      (ih (Nat.div_le_div_right hij))

private def unitRate (u v d : ℕ) :=
  min ((scale*upper 3 ((v-1)/d+1)) ⌈/⌉ u) (((16*scale) ⌈/⌉ d)+((32*scale) ⌈/⌉ u))

private theorem ceil_bound (a : ℕ) {b : ℕ} (hb : 0<b) : a ≤ (a ⌈/⌉ b)*b := by
  rw [Nat.mul_comm]
  exact (ceilDiv_le_iff_le_mul hb).mp le_rfl

private theorem unit_bound {u v L d : ℕ} (h₀ : 0<u) (hu : u≤L) (hv : L≤v) (hd : 0<d) :
    scale*upper 3 ((L-1)/d+1) ≤ unitRate u v d*L := by
  have h₁ := Nat.mul_le_mul_left scale (upper_mono 3 (Nat.add_le_add_right
    (Nat.div_le_div_right (c:=d) (Nat.sub_le_sub_right hv 1)) 1))
  have h₂ := ceil_bound (scale*upper 3 ((v-1)/d+1)) h₀
  have h₃ : 16*scale*((L-1)/d) ≤ ((16*scale) ⌈/⌉ d)*L := calc
    _ ≤ (((16*scale) ⌈/⌉ d)*d)*((L-1)/d) := Nat.mul_le_mul_right _ (ceil_bound _ hd)
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ((Nat.mul_div_le (L-1) d).trans (Nat.sub_le L 1))
  have h₄ := (ceil_bound (32*scale) h₀).trans (Nat.mul_le_mul_left _ hu)
  have hh := Nat.mul_le_mul_left scale (upper_mean 3 ((L-1)/d+1))
  have ht : scale*(2*2^3*((L-1)/d+1+1))=16*scale*((L-1)/d)+32*scale := by ring
  rw [ht] at hh
  unfold unitRate
  rcases le_total ((scale*upper 3 ((v-1)/d+1)) ⌈/⌉ u) (((16*scale) ⌈/⌉ d)+((32*scale) ⌈/⌉ u)) with h|h
  · rw [min_eq_left h]; exact h₁.trans (h₂.trans (Nat.mul_le_mul_left _ hu))
  · rw [min_eq_right h,Nat.add_mul]; omega

private def rate (u v k p : ℕ) := ∑ j∈Icc 1 (k+1), unitRate u v (p^j)

/-- One upper bound for the odd-prime cost per unit of length on the whole interval. -/
private def lineTarget (u v k : ℕ) :=
  let m := anchor v
  calibrationBlock (fun p ↦ if 2<p ∧ p≤m then rate u v k p else 0) 0 (m.log2+1)

private theorem lineTarget_bound {u v L : ℕ} (h₀ : 0<u) (hu : u≤L) (hv : L≤v) (k : ℕ) :
    scale*total L k (anchor L) ≤ lineTarget u v k*L := by
  have hp {p : ℕ} (h : 0<p) : scale*cost L k p ≤ rate u v k p*L := by
    simp only [cost,rate,mul_sum,sum_mul]
    exact sum_le_sum fun j _ ↦ unit_bound h₀ hu hv (pow_pos h j)
  have hs := sum_le_sum (s:=(anchor L).primesLE.erase 2) (fun p h ↦ hp
    (Nat.prime_of_mem_primesLE (mem_of_mem_erase h)).pos)
  rw [←mul_sum,←sum_mul] at hs
  have hsub := sum_le_sum_of_subset (f:=rate u v k) (erase_subset_erase 2
    (Nat.primesLE_mono (anchor_mono hv)))
  exact hs.trans (Nat.mul_le_mul_right _ (hsub.trans (odd_calibration _ Nat.lt_log2_self)))

private def target (u v : ℕ) (s : Support) := s.combine (lineTarget u v)

private theorem target_bound {u v L : ℕ} (h₀ : 0<u) (hu : u≤L) (hv : L≤v) (s : Support) :
    scale*s.charge L (anchor L) ≤ target u v s*L := by
  cases s with
  | two => exact lineTarget_bound h₀ hu hv 2
  | three => exact lineTarget_bound h₀ hu hv 3
  | pair =>
    change scale*(_+_) ≤ (_+_)*L
    rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (lineTarget_bound h₀ hu hv 1) (lineTarget_bound h₀ hu hv 2)

private theorem stretch {a b c u L : ℕ} (hu₀ : 0<u) (hu : u≤L) (h : a*u+b≤c*u) :
    a*L+b≤c*L := by
  have hac : a≤c := Nat.le_of_mul_le_mul_right (by omega) hu₀
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hu
  have hh := Nat.mul_le_mul_right t hac
  rw [Nat.mul_add,Nat.mul_add]
  omega

private def logLower (u : ℕ) := ((u/3)^64).log2
private def logUpper (v : ℕ) := (v^64).log2+1
private def logRate (u v : ℕ) := (scale*(17300*64*u+29*(640000+6932*logUpper v))) ⌈/⌉
  (6931*logLower u*u)

/-- Apply the factorial source bound on the entire interval. Binary powers bracket both logs. -/
private theorem log_source {u v L : ℕ} (h₀ : 180≤u) (hu : u≤L) (hv : L≤v) :
    scale*rough L (L/3) ≤ logRate u v*L := by
  let e := logLower u
  let j := logUpper v
  have hm : 0<u/3 := by omega
  have he : 0<e := by
    apply Nat.lt_of_lt_of_le (by decide : 0<1)
    exact (Nat.le_log2 (pow_ne_zero _ hm.ne')).mpr (by
      exact (by decide : (2:ℕ)^1≤2^64).trans (Nat.pow_le_pow_left (by omega) _))
  have hlow : (2:ℝ)^e≤((L/3:ℕ):ℝ)^64 := by
    exact_mod_cast (Nat.log2_self_le (pow_ne_zero 64 hm.ne')).trans
      (Nat.pow_le_pow_left (Nat.div_le_div_right (c:=3) hu) 64)
  have hhigh : (L:ℝ)^64≤(2:ℝ)^j := by
    exact_mod_cast (Nat.pow_le_pow_left hv 64).trans Nat.lt_log2_self.le
  have zl := Real.log_le_log (by positivity) hlow
  have hLpos : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have zu := Real.log_le_log (by positivity : (0:ℝ)<(L:ℝ)^64) hhigh
  rw [Real.log_pow,Real.log_pow] at zl zu
  norm_num1 at zl zu
  have lelog : (0.6931:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have gelog : Real.log 2≤0.6932 := by linarith [Real.log_two_lt_d9]
  have hzl : (e:ℝ)*0.6931≤64*Real.log ((L/3:ℕ):ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left lelog (Nat.cast_nonneg (α:=ℝ) e),zl]
  have hzu : 64*Real.log (L:ℝ)≤(j:ℝ)*0.6932 := by
    linarith only [mul_le_mul_of_nonneg_left gelog (Nat.cast_nonneg (α:=ℝ) j),zu]
  have src := source_kernel (L:=L) (by omega)
  have bound : 6931*e*rough L (L/3) ≤ 17300*64*L+29*(640000+6932*j) := by
    have hz := mul_le_mul_of_nonneg_right hzl (Nat.cast_nonneg (α:=ℝ) (rough L (L/3)))
    dsimp only [rough] at hz ⊢
    push_cast at hz
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [hz,src,hzu]
  let c := 6931*e
  let F := 29*(640000+6932*j)
  have hcp : 0<c := Nat.mul_pos (by decide) he
  have hR := ceil_bound (scale*(17300*64*u+F)) (Nat.mul_pos hcp (by omega : 0<u))
  change _≤logRate u v*(c*u) at hR
  have hh : (scale*(17300*64))*u+scale*F ≤ (c*logRate u v)*u := by
    simpa only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (logRate u v) c] using hR
  have hh' := stretch (by omega : 0<u) hu hh
  have ht := Nat.mul_le_mul_left scale bound
  change scale*(c*rough L (L/3))≤scale*(17300*64*L+F) at ht
  apply Nat.le_of_mul_le_mul_left _ hcp
  calc
    _ = scale*(c*rough L (L/3)) := by ring
    _ ≤ scale*(17300*64*L+F) := ht
    _ ≤ c*(logRate u v*L) := by simpa only [Nat.mul_add,←Nat.mul_assoc] using hh'

private def extra (u : ℕ) := divisors.filter (·≤anchor u)
private def cofactorBand (u v : ℕ) (s : Support) : Bool :=
  let ps := extra u
  admissible (ps++base) && ((ps++base).all fun p ↦ decide (0<p ∧ p≤anchor u)) &&
    decide (target u v s*u+scale*maxDebt u v s ≤ (scale*slope s+s.coeff*gain u v ps)*u)

private def logBand (u v : ℕ) (s : Support) : Bool :=
  decide (180≤u ∧ (s.coeff*logRate u v+target u v s)*u+scale*16*s.rank ≤ scale*16*s.rank*u)

private theorem band_sound {u v L : ℕ} {s : Support} (h₀ : 0<u) (hu : u≤L) (hv : L≤v)
    (hb : logBand u v s ∨ cofactorBand u v s) :
    s.price L (anchor L) ≤ s.rank*lower 3 (L-1) := by
  have ht := target_bound h₀ hu hv s
  have hpos : 0<scale := by decide
  apply Nat.le_of_mul_le_mul_left _ hpos
  simp only [Support.price,Nat.mul_add,←Nat.mul_assoc]
  rcases hb with hb|hb
  · obtain ⟨hs,hc⟩ := of_decide_eq_true hb
    have he : anchor L=L/3 := max_eq_right (by omega : 2≤L/3)
    have hrat := Nat.mul_le_mul_left s.coeff (log_source hs hu hv)
    rw [←he] at hrat
    have hh := stretch h₀ hu hc
    have hl := Nat.mul_le_mul_left (scale*s.rank) (lower_mean 3 (L-1))
    have hL : L-1+1=L := by omega
    cases s <;> simp only [scale,Support.rank,Support.coeff,Support.combine,Nat.mul_add,
      Nat.add_mul,Nat.mul_assoc] at ht hrat hh hl ⊢ <;> norm_num1 at ht hrat hh hl ⊢ <;> omega
  · simp only [cofactorBand,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hb
    obtain ⟨⟨ha,hp⟩,hc⟩ := hb
    have hs := Nat.mul_le_mul_left s.coeff (scaled_source ha hp hu hv)
    have hd := Nat.mul_le_mul_left scale (budget_seed h₀ hu hv s)
    have hh := stretch h₀ hu hc
    cases s <;> simp only [scale,slope,Support.rank,Support.coeff,Support.combine,Nat.mul_add,
      Nat.add_mul,Nat.mul_assoc] at ht hs hd hh ⊢ <;> norm_num1 at ht hs hd hh ⊢ <;> omega

/-- Up to eight, counting odd integers is enough. No prime counts enter the comparison. -/
private theorem first_support {L : ℕ} (hl : 2≤L) (hu : L<9) :
    Support.pair.price L 2 ≤ Support.pair.rank*lower 3 (L-1) := by
  have odd (n : ℕ) : n.primeCounting-(2:ℕ).primeCounting ≤ (n-n/2)-1 := by
    by_cases h : 2≤n
    · have hh := prime_diff_le_sift (by decide : admissible [2]) (a:=2) (b:=n)
        (by simp) h
      simpa only [sift_cons,show ∀ j, sift [] j=j from fun _ ↦ rfl] using hh
    · have hh := Nat.monotone_primeCounting (le_of_not_ge h)
      omega
  have hq : (2:ℕ).primesLE.erase 2=∅ := by decide
  have h₁ := odd L
  have h₂ := odd (L/2)
  change 72*rough L 2+(total L 1 2+total L 2 2) ≤ 5*lower 3 (L-1)
  simp only [total,hq,sum_empty,add_zero]
  by_cases h : L=7
  · subst L
    have hR : rough 7 2≤7 := by dsimp only [rough]; norm_num1 at h₁ h₂ ⊢; omega
    have hb : lower 3 (7-1)=102 := by decide
    rw [hb]; omega
  · have hR : rough L 2≤L-1 := by
      dsimp only [rough]
      by_cases hs : L≤5
      · have hq : L/2≤2 := by omega
        have hh := Nat.monotone_primeCounting hq
        omega
      · have he : L=6 ∨ L=8 := by omega
        rcases he with rfl|rfl <;> norm_num1 at h₁ h₂ ⊢ <;> omega
    have hm := lower_mean 3 (L-1)
    norm_num1 at hm
    omega

private def covers (test : ℕ → ℕ → Support → Bool) : List (ℕ × Support) → ℕ → ℕ → Bool
  | [],u,limit => decide (limit≤u)
  | (v,s)::rest,u,limit => test u v s && covers test rest (v+1) limit

private theorem covers_sound {test : ℕ → ℕ → Support → Bool} {rows : List (ℕ × Support)}
    (hs : ∀ a b s, test a b s → logBand a b s ∨ cofactorBand a b s)
    {u limit L : ℕ} (hc : covers test rows u limit) (h₀ : 0<u) (hu : u≤L) (hl : L<limit) :
    ∃ s : Support, s.price L (anchor L) ≤ s.rank*lower 3 (L-1) := by
  induction rows generalizing u with
  | nil => have := of_decide_eq_true hc; omega
  | cons row rest ih =>
    obtain ⟨v,s⟩ := row
    obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp hc
    by_cases hv : L≤v
    · exact ⟨s,band_sound h₀ hu hv (hs _ _ _ hb)⟩
    · exact ih hr (by omega) (by omega)

private def cofactorRanges : List (ℕ × Support) :=
  [(10,.pair),(12,.pair),(14,.pair),(18,.pair),(20,.pair),(24,.pair),
   (29,.two),(32,.pair),(36,.pair),(41,.two),(48,.two),(54,.two),
   (66,.two),(74,.two),(85,.two),(98,.two),(110,.two),(122,.two),
   (146,.two),(176,.two),(212,.two),(264,.two),(320,.two),(410,.two),
   (526,.two),(686,.two),(951,.three),(1436,.three),(1571,.two)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cofactor_checked : covers cofactorBand cofactorRanges 9 1572 := by decide +kernel

private def logarithmicRanges : List (ℕ × Support) :=
  [(1572,.two),(1573,.two),(1575,.two),(1578,.two),(1582,.two),(1586,.two),
   (1591,.two),(1598,.two),(1606,.two),(1620,.two),(1632,.two),(1648,.two),
   (1670,.two),(1690,.three),(1712,.three),(1742,.three),(1779,.three),(1820,.three),
   (1865,.three),(1928,.three),(2018,.three),(2157,.three),(2360,.three),(2648,.three),
   (3116,.three),(3902,.three),(5258,.three),(7898,.three),(9215,.three)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem logarithmic_checked : covers logBand logarithmicRanges 1572 9216 := by decide +kernel

/-- The mixed supporting lines cover every admissible short interval. -/
theorem window {S : Finset ℕ} {y x L : ℕ} (hS : ∀p∈S, p.Prime ∧ p≤y)
    (hp : y.Prime) (hy : y≤L) (h₃ : L<3*y) (hl : L<9216) :
    (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  have hz := anchor_le hp.two_le h₃
  have ha : L<3*(anchor L+1) := by have := floor_le_anchor L; omega
  have lowerCut : ∃ s : Support, s.price L (anchor L) ≤ s.rank*lower 3 (L-1) := by
    by_cases h : L<9
    · have he : anchor L=2 := max_eq_left (by omega)
      exact ⟨.pair,he ▸ first_support (hp.two_le.trans hy) h⟩
    by_cases hm : L<1572
    · exact covers_sound (fun _ _ _ h ↦ Or.inr h) cofactor_checked (by decide) (by omega) hm
    · exact covers_sound (fun _ _ _ h ↦ Or.inl h) logarithmic_checked (by decide) (by omega) hl
  obtain ⟨s,hs⟩ := lowerCut
  exact s.window hS hp h₃ ((s.antitone (le_max_left ..) ha hz hy).trans hs)

end ErdosSuranyi708.GeometricSieve.Short
