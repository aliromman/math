module

public import conjectures.ErdosSuranyi708.Pointwise.Profiles
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.BigOperators.Intervals


@[expose] public section

namespace ErdosSuranyi708.GeometricSieve.Medium
open Finset

/-- The wheel contains the primes at most 1201. Divisibility by 1201! certifies
that the test includes every larger prime. -/
def wheel : ℕ := 274007178124938097326968412468922393972921437263523127054058214043961003437296581636897638133068791283796731918103109007349659640580750326540528876807938664283990480310276907699451298722256718875414981599606161264150428173890254301462531397682464298631905646355001915173027683513059861045928425362897325588065068783178708381085313009924757889626927131044850944698124560698119354022465068939098143480363754188058496511664185930152095029322700604229437912280364723831908416510169967356864508405683434852370

private theorem wheel_dvd : wheel ∣ Nat.factorial 1201 := by decide +kernel

def good (p : ℕ) : Bool :=
  if p ≤ 1201 then decide p.Prime else decide (p.gcd wheel = 1)

theorem good_prime {p : ℕ} (hp : p.Prime) : good p := by
  by_cases h : p ≤ 1201
  · simp [good,h,hp]
  · simp only [good,h,ite_false,decide_eq_true_eq]
    exact (hp.coprime_factorial_of_lt (lt_of_not_ge h)).of_dvd_right wheel_dvd

def scale : ℕ := 1073741824
def cost (p : ℕ) : ℕ := if 2 < p then scale / (p-1) + 1 else 0

def candidates (n : ℕ) := (Ioc 0 n).filter fun p ↦ good p = true
def count (n : ℕ) := (candidates n).card
def moment (n : ℕ) := ∑ p ∈ candidates n, cost p

private lemma candidate_mono : Monotone candidates := by
  intro i j h p hp
  obtain ⟨⟨h₁,h₂⟩,hg⟩ := (by simpa only [candidates,mem_filter,mem_Ioc] using hp :
    (0 < p ∧ p ≤ i) ∧ good p = true)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂.trans h⟩,hg⟩

theorem count_mono : Monotone count := fun _ _ h ↦ card_le_card (candidate_mono h)
theorem moment_mono : Monotone moment := fun _ _ h ↦ sum_le_sum_of_subset (candidate_mono h)

private lemma prime_sub (n : ℕ) : n.primesLE ⊆ candidates n := by
  intro p hp
  obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,h⟩,good_prime hp⟩

theorem pi_le (n : ℕ) : n.primeCounting ≤ count n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact card_le_card (prime_sub n)

theorem pi_diff_le (i j : ℕ) : i.primeCounting - j.primeCounting ≤ count i - count j := by
  by_cases h : j ≤ i
  · rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,
      ← card_sdiff_of_subset (Nat.primesLE_mono h)]
    change _ ≤ (candidates i).card - (candidates j).card
    rw [← card_sdiff_of_subset (candidate_mono h)]
    apply card_le_card
    intro p hp
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨prime_sub i hi, fun h' ↦ hj (Nat.mem_primesLE.mpr
      ⟨(mem_Ioc.mp (mem_filter.mp h').1).2,(Nat.mem_primesLE.mp hi).2⟩)⟩
  · rw [Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting (le_of_not_ge h))]
    exact Nat.zero_le _

theorem odd_le (L y : ℕ) : oddUnits L y ≤ L * moment y / scale := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < scale)).mpr
  unfold oddUnits moment
  rw [sum_mul, mul_sum]
  have hsub := (erase_subset 2 y.primesLE).trans (prime_sub y)
  apply le_trans _ (sum_le_sum_of_subset (f := fun p ↦ L * cost p) hsub)
  apply sum_le_sum
  intro p h
  obtain ⟨h₂,hp⟩ := mem_erase.mp h
  have hprime := (Nat.mem_primesLE.mp hp).2
  have h₂' : 2 < p := by have := hprime.two_le; omega
  rw [cost,ite_eq_left h₂']
  let F := L.factorial.factorization p
  have hq : F * (p-1) ≤ L :=
    (Nat.le_div_iff_mul_le (by omega)).mp (Nat.factorization_factorial_le_div_pred hprime L)
  have hD : scale ≤ (p-1) * (scale/(p-1)+1) := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < p-1)).mp (Nat.lt_succ_self (scale/(p-1)))
    simpa [Nat.mul_comm] using this.le
  calc
    F * scale ≤ F * ((p-1) * (scale/(p-1)+1)) := Nat.mul_le_mul_left _ hD
    _ = (F * (p-1)) * _ := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hq

structure Row where
  x : ℕ
  c : ℕ
  h : ℕ
deriving DecidableEq, Inhabited

def Row.Valid (r : Row) := r.c = count r.x ∧ r.h = moment r.x

def scan : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, c,h => (c,h)
  | k+1,t,c,h => if good (t+1) then scan k (t+1) (c+1) (h+cost (t+1))
    else scan k (t+1) c h

private theorem stats_step (t : ℕ) :
    count (t+1) = count t + (if good (t+1) then 1 else 0) ∧
    moment (t+1) = moment t + (if good (t+1) then cost (t+1) else 0) := by
  have hn : t+1 ∉ candidates t := fun h ↦ (Nat.not_succ_le_self _)
    (mem_Ioc.mp (mem_filter.mp h).1).2
  unfold count moment
  have he : candidates (t+1) = if good (t+1) then insert (t+1) (candidates t) else candidates t := by
    unfold candidates
    rw [← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le t), filter_insert]
  by_cases h : good (t+1)
  · simp [he,h,hn,add_comm (cost _)]
  · simp [he,h]

private theorem scan_stats (k t : ℕ) :
    scan k t (count t) (moment t) = (count (t+k),moment (t+k)) := by
  induction k generalizing t with
  | zero => simp [scan]
  | succ k ih =>
    have he := stats_step t
    have ht : t + (k+1) = t+1+k := by omega
    by_cases h : good (t+1)
    · simp only [scan,h,ite_true,ht]
      simp only [h,ite_true] at he
      rw [←he.1,←he.2,ih]
    · simp [scan,h,ht]
      simp [h] at he
      rw [←he.1,←he.2,ih]

def checkStep (a b : Row) : Bool :=
  decide (a.x ≤ b.x) && decide (scan (b.x-a.x) a.x a.c a.h = (b.c,b.h))

theorem valid_step {a b : Row} (ha : a.Valid) (hc : checkStep a b) : b.Valid := by
  obtain ⟨hx,he⟩ : a.x ≤ b.x ∧ scan (b.x-a.x) a.x a.c a.h = (b.c,b.h) := by simpa [checkStep] using hc
  rw [ha.1,ha.2,scan_stats, Nat.add_sub_of_le hx] at he
  exact ⟨(Prod.mk.inj he).1.symm,(Prod.mk.inj he).2.symm⟩

theorem zero_valid : (⟨0,0,0⟩:Row).Valid := by
  simp [Row.Valid,count,moment,candidates]

end ErdosSuranyi708.GeometricSieve.Medium

namespace ErdosSuranyi708.GeometricSieve.Medium

/-- Each leaf certifies the prime counts and reciprocal sum between two sample points. -/
inductive Grid where
  | leaf
  | node (left : Grid) (s : Row) (right : Grid)

def Grid.check : Grid → Row → Row → Bool
  | .leaf,a,b => checkStep a b
  | .node l s r,a,b => l.check a s && r.check s b

def Grid.Valid : Grid → Prop
  | .leaf => True
  | .node l s r => l.Valid ∧ s.Valid ∧ r.Valid

theorem Grid.valid_of_check (g : Grid) {a b : Row} (ha : a.Valid) (hc : g.check a b) :
    b.Valid ∧ g.Valid := by
  induction g generalizing a b with
  | leaf => exact ⟨valid_step ha hc,trivial⟩
  | node l s r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hs,hvl⟩ := il ha hl
    obtain ⟨hb,hvr⟩ := ir hs hr
    exact ⟨hb,hvl,hs,hvr⟩

def Grid.lookup : Grid → ℕ → Row
  | .leaf, _ => ⟨0,0,0⟩
  | .node l s r, x => if x < s.x then l.lookup x else if s.x < x then r.lookup x else s

theorem Grid.lookup_valid (g : Grid) (hg : g.Valid) (x : ℕ) : (g.lookup x).Valid := by
  induction g with
  | leaf => exact zero_valid
  | node l s r il ir =>
    rw [Grid.lookup]
    split
    · exact il hg.1
    · split
      · exact ir hg.2.2
      · exact hg.2.1

end ErdosSuranyi708.GeometricSieve.Medium

namespace ErdosSuranyi708.GeometricSieve.Medium

instance (N Q a b d : ℕ) : Decidable (inactiveBound N Q a b d) :=
  inferInstanceAs (Decidable (_ ≤ _))
instance (N L Q a b d : ℕ) : Decidable (activeBound N L Q a b d) :=
  inferInstanceAs (Decidable (_ ≤ _))

def support (N L Q a b : ℕ) : Bool :=
  (List.range 9).any (fun d ↦ decide (inactiveBound N Q a b d)) &&
    (List.range 9).any (fun d ↦ decide (activeBound N L Q a b d))

private theorem support_sound {N L Q a b : ℕ} (hc : support N L Q a b) :
    BinaryBounds N L Q a b := by
  obtain ⟨⟨d,_,hd⟩,⟨e,_,he⟩⟩ := (by simpa only [support,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq] using hc :
    (∃ d ∈ List.range 9, inactiveBound N Q a b d) ∧
    (∃ e ∈ List.range 9, activeBound N L Q a b e))
  exact ⟨⟨d,hd⟩,⟨e,he⟩⟩

def rect (g : Grid) (u v lo hi : ℕ) : Bool :=
  let lower := g.lookup lo
  let upper := g.lookup hi
  let full := g.lookup v
  let half := g.lookup (v/2)
  decide (lower.x=lo ∧ upper.x=hi ∧ full.x=v ∧ half.x=v/2) &&
    support (u-upper.c) v (v*upper.h/scale) (full.c-lower.c) (half.c-lower.c)

private theorem rect_sound (g : Grid) (hg : g.Valid) {u v lo hi L y : ℕ}
    (hrect : rect g u v lo hi) (h₁ : u ≤ L) (h₂ : L ≤ v) (h₃ : lo ≤ y) (h₄ : y ≤ hi) :
    TerminalBounds L y := by
  rw [rect,Bool.and_eq_true,decide_eq_true_eq] at hrect
  obtain ⟨⟨el,eu,ef,eh⟩,hb⟩ := hrect
  have hm (x : ℕ) (he : (g.lookup x).x=x) :
      (g.lookup x).c=count x ∧ (g.lookup x).h=moment x := by
    have hv := g.lookup_valid hg x
    simpa only [Row.Valid,he] using hv
  rw [(hm lo el).1,(hm hi eu).1,(hm hi eu).2,(hm v ef).1,(hm (v/2) eh).1] at hb
  refine ⟨_,v,_,_,_,tsub_le_tsub h₁ ((pi_le y).trans (count_mono h₄)),h₂,?_,?_,?_,support_sound hb⟩
  · exact (odd_le L y).trans (Nat.div_le_div_right (Nat.mul_le_mul h₂ (moment_mono h₄)))
  · exact (pi_diff_le L y).trans (tsub_le_tsub (count_mono h₂) (count_mono h₃))
  · exact (pi_diff_le (L/2) y).trans
      (tsub_le_tsub (count_mono (Nat.div_le_div_right h₂)) (count_mono h₃))

def block (g : Grid) (u v : ℕ) : Bool :=
  rect g u v (u/3) (2*v/5) && rect g u v (2*u/5) (v/2) && rect g u v (u/2) v

private theorem block_sound (g : Grid) (hg : g.Valid) {u v L y : ℕ}
    (hb : block g u v) (h₁ : u ≤ L) (h₂ : L ≤ v) (hy : y ≤ L) (h₃ : L < 3*y) :
    TerminalBounds L y := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := (by simpa only [block,Bool.and_eq_true] using hb :
    (rect g u v (u/3) (2*v/5)=true ∧ rect g u v (2*u/5) (v/2)=true) ∧ rect g u v (u/2) v=true)
  by_cases h : y ≤ 2*v/5
  · exact rect_sound g hg ha h₁ h₂ (by omega) h
  by_cases h' : y ≤ v/2
  · exact rect_sound g hg hb h₁ h₂ (by omega) h'
  exact rect_sound g hg hc h₁ h₂ (by omega) (hy.trans h₂)

/-- Check increasingly long intervals of lengths. -/
def band (g : Grid) (limit : ℕ) : ℕ → ℕ → Bool
  | 0, u => decide (limit ≤ u)
  | k+1, u => if limit ≤ u then true else
    let v := min (limit-1) (u+u/100)
    block g u v && band g limit k (v+1)

theorem band_sound (g : Grid) (hg : g.Valid) {limit k u L y : ℕ}
    (hc : band g limit k u) (hu : u ≤ L) (hL : L < limit) (hy : y ≤ L)
    (h₃ : L < 3*y) : TerminalBounds L y := by
  induction k generalizing u with
  | zero =>
    have := of_decide_eq_true hc
    omega
  | succ k ih =>
    have hn : ¬ limit ≤ u := by omega
    rw [band,ite_eq_right hn,Bool.and_eq_true] at hc
    by_cases hv : L ≤ min (limit-1) (u+u/100)
    · exact block_sound g hg hc.1 hu hv hy h₃
    · exact ih hc.2 (by omega)

end ErdosSuranyi708.GeometricSieve.Medium
