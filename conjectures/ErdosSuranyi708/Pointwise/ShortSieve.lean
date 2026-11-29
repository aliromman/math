module

public import conjectures.ErdosSuranyi708.Pointwise.ShortBudget
public import conjectures.ErdosSuranyi708.Pointwise.PrimeMoment

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve.Short
open Finset

abbrev base : List ℕ := [3,2]
def divisors := [31,29,23,19,17,13,11,7,5]

def survivors (ps : List ℕ) (n : ℕ) :=
  2*(sift ps n-sift ps (n/3))+(sift ps (n/2)-sift ps (n/3))

abbrev seed := survivors base

/-- The seed and the lower binary mass both have linear growth on each residue modulo 72. -/
private theorem periods (n : ℕ) :
    seed (n+72) = seed n+36 ∧ lower 3 (n+72) = lower 3 n+1152 := by
  have shift (a b : ℕ) : sift base (a+6*b) = sift base a+2*b := by
    simp only [base,sift_cons,show ∀ n, sift [] n=n from fun _ ↦ rfl]
    rw [show (a+6*b)/2=a/2+3*b by omega,show (a+6*b)/3=a/3+2*b by omega,
      show (a/3+2*b)/2=(a/3)/2+b by omega]
    omega
  constructor
  · have hm := sift_mono (by decide : admissible base)
    have ha := hm (Nat.div_le_self n 3)
    have hb := hm (show n/3≤n/2 by omega)
    simp only [seed,survivors,show (n+72)/3=n/3+24 by omega,show (n+72)/2=n/2+36 by omega,
      shift n 12,shift (n/3) 4,shift (n/2) 6]
    omega
  · simp only [lower,digits]
    rw [show (n+72)/2=n/2+36 by omega,show (n+72)%2=n%2 by omega,
      show (n/2+36)/2=n/2/2+18 by omega,show (n/2+36)%2=(n/2)%2 by omega,
      show (n/2/2+18)/2=n/2/2/2+9 by omega,show (n/2/2+18)%2=(n/2/2)%2 by omega]
    omega

/-- The least cutoff needed for the supporting lines. -/
def anchor (L : ℕ) := max 2 (L/3)

theorem anchor_mono {a b : ℕ} (h : a≤b) : anchor a≤anchor b :=
  max_le_max le_rfl (Nat.div_le_div_right h)

theorem floor_le_anchor (L : ℕ) : L/3≤anchor L := le_max_right ..

theorem anchor_le {L y : ℕ} (hy : 2≤y) (h : L<3*y) : anchor L≤y :=
  max_le hy (by omega)

private theorem prime_survivors {ps : List ℕ} {n : ℕ} (ha : admissible ps)
    (hc : ∀ p∈ps, 0<p ∧ p≤anchor n) : rough n (anchor n) ≤ survivors ps n := by
  have part {b : ℕ} : b.primeCounting-(anchor n).primeCounting≤sift ps b-sift ps (n/3) := by
    by_cases h : anchor n≤b
    · exact (prime_diff_le_sift ha hc h).trans
        (Nat.sub_le_sub_left (sift_mono ha (floor_le_anchor n)) _)
    · have hh := Nat.monotone_primeCounting (le_of_not_ge h)
      omega
  dsimp only [rough,survivors]
  have h₁ := part (b:=n)
  have h₂ := part (b:=n/2)
  omega

private theorem survivors_cons {p : ℕ} {ps : List ℕ} (ha : admissible (p::ps)) (n : ℕ) :
    survivors (p::ps) n + survivors ps (n/p) = survivors ps n := by
  have ht : admissible ps := (Bool.and_eq_true_iff.mp ha).2
  have hm := sift_mono ht
  have hnew := sift_mono ha
  have part (b : ℕ) (hb : n/3≤b) :
      (sift (p::ps) b-sift (p::ps) (n/3))+
        (sift ps (b/p)-sift ps ((n/3)/p)) = sift ps b-sift ps (n/3) := by
    have h₁ := hm (Nat.div_le_self b p)
    have h₂ := hm (Nat.div_le_self (n/3) p)
    have h₃ := hm (Nat.div_le_div_right (c:=p) hb)
    have h₄ := hnew hb
    rw [sift_cons,sift_cons] at h₄ ⊢
    omega
  have h₁ := part n (Nat.div_le_self n 3)
  have h₂ := part (n/2) (by omega)
  have comm (q : ℕ) : n/p/q=n/q/p := by simp [Nat.div_div_eq_div_mul,Nat.mul_comm]
  dsimp [survivors]
  rw [comm 3,comm 2]
  omega

def scale : ℕ := 10000
def slope (s : Support) := 16*s.rank-s.coeff/2

def debt (s : Support) (n : ℕ) :=
  s.coeff*seed (n+1)+slope s*(n+1)-s.rank*lower 3 n

private theorem period_debt (s : Support) (n : ℕ) :
    s.coeff*seed (n+1)+slope s*(n+1) ≤ s.rank*lower 3 n+debt s (n%72) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n<72
    · rw [Nat.mod_eq_of_lt h]; dsimp only [debt]; omega
    · let m := n-72
      have hm := ih m (by dsimp [m]; omega)
      rw [show n=m+72 by dsimp [m]; omega,show m+72+1=m+1+72 by omega,(periods (m+1)).1,(periods m).2,
        show (m+72)%72=m%72 by omega]
      cases s <;> norm_num [slope,Support.rank,Support.coeff,Support.combine] at hm ⊢ <;> omega

def maxDebt (u v : ℕ) (s : Support) := (0 :: (List.range (min 72 (v-u+1))).map
  (fun i ↦ debt s ((u+i-1)%72))).max (by simp)

theorem budget_seed {u v L : ℕ} (h₀ : 0<u) (hu : u≤L) (hv : L≤v) (s : Support) :
    s.coeff*seed L+slope s*L ≤ s.rank*lower 3 (L-1)+maxDebt u v s := by
  let i := (L-u)%72
  have hi : i<min 72 (v-u+1) := by dsimp [i]; omega
  have hr : (u+i-1)%72=(L-1)%72 := by dsimp [i]; omega
  have hh := period_debt s (L-1)
  rw [show L-1+1=L by omega] at hh
  apply hh.trans
  apply Nat.add_le_add_left
  have hm : debt s ((L-1)%72) ∈ (List.range (min 72 (v-u+1))).map
      (fun i ↦ debt s ((u+i-1)%72)) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,by rw [hr]⟩
  exact List.le_max_of_mem (List.mem_cons_of_mem _ hm)

/-- A multiple saved by a sieve prime has a smaller cofactor. Take the least
saving per unit of length over the possible cofactors. -/
def saving (ps : List ℕ) (p u v : ℕ) : ℕ :=
  let a := u/p
  (scale :: (List.range (v/p-a+1)).map (fun i ↦
    scale*survivors ps (a+i) / min v ((a+i+1)*p-1))).min (by simp)

private theorem saving_le {u v L p : ℕ} (ps : List ℕ) (hp : 0<p) (hu : u≤L) (hv : L≤v) :
    saving ps p u v * L ≤ scale*survivors ps (L/p) := by
  let a := u/p
  have ha : a≤L/p := Nat.div_le_div_right hu
  have hb := Nat.div_le_div_right (c:=p) hv
  have he : a+(L/p-a)=L/p := by omega
  let b := min v ((L/p+1)*p-1)
  have hlb : L≤b := by
    have h := Nat.lt_mul_div_succ L hp
    dsimp [b]
    rw [Nat.mul_comm] at h
    omega
  have hmem : scale*survivors ps (L/p)/b ∈
      (List.range (v/p-a+1)).map (fun i ↦ scale*survivors ps (a+i)/min v ((a+i+1)*p-1)) :=
    List.mem_map.mpr ⟨L/p-a,List.mem_range.mpr (by omega),by rw [he]⟩
  have hh : saving ps p u v ≤ scale*survivors ps (L/p)/b := List.min_le_of_mem (List.mem_cons_of_mem _ hmem)
  exact (Nat.mul_le_mul hh hlb).trans (Nat.div_mul_le_self ..)

def gain (u v : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => gain u v ps+saving (ps++base) p u v

theorem scaled_source {u v L : ℕ} {ps : List ℕ} (ha : admissible (ps++base))
    (hp : ∀ q∈ps++base, 0<q ∧ q≤anchor u) (hu : u≤L) (hv : L≤v) :
    scale*rough L (anchor L)+gain u v ps*L ≤ scale*seed L := by
  have hh (qs : List ℕ) (hq : admissible (qs++base)) :
      scale*survivors (qs++base) L+gain u v qs*L ≤ scale*seed L := by
    induction qs with
    | nil => simp [gain,seed,survivors]
    | cons p qs ih =>
      have ht : admissible (qs++base) := (Bool.and_eq_true_iff.mp hq).2
      have hh := ih ht
      have he := survivors_cons hq L
      have pp : p.Prime := (of_decide_eq_true (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hq).1).1)
      have hs := saving_le (qs++base) pp.pos hu hv
      rw [gain,Nat.add_mul]
      change scale*survivors (p::(qs++base)) L+_ ≤ _
      change survivors (p::(qs++base)) L+survivors (qs++base) (L/p)=survivors (qs++base) L at he
      rw [←he,Nat.mul_add] at hh
      omega
  have ht := prime_survivors ha (fun q h ↦
    ⟨(hp q h).1,(hp q h).2.trans (anchor_mono hu)⟩)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left scale ht) _).trans (hh ps ha)

end ErdosSuranyi708.GeometricSieve.Short
