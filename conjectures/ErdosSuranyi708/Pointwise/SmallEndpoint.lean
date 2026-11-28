module

public import conjectures.ErdosSuranyi708.Pointwise.MediumBounds
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum

namespace ErdosSuranyi708.GeometricSieve.Small
open Finset Medium

/-- Bit n marks a prime. The kernel checks all entries through 1999. -/
@[expose] public def bits : ℕ := 0xa20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
/-- Each 42-bit block stores the count and scaled moment at the next multiple of 16, starting at zero. -/
private def anchors : ℕ := 0x1082213bd2b4200393aca50800e4eb2941f7d132c9d07bd546f2541e6bffac8d077865bb2141d0fe93479070f46e51b41bf61abc6906eb9ebd1941b1e204c5d06b553bb16419af420449066bd08112418ced14c3d060df3f70d4179f7db42d05ae11a7084166acf5c1d05736383054152f8a7c0d0537db1b02413ece563fd04a9a284fb4125469fbe90456c0eaf74105ebbd3d103ed43def240f09462bc103ac9e2aef40dab098bb1032874f8e940beec3b39d02b7dd22e440971128b81022df3a6de4085a0cdb7501fec482dc406db35036501b6cd40d9406db350365016c6754d64041e9f6b4900bb40c4cf4021fbb0b350053a0e6cb400e477fb28ffce07aec63fe5ebf8310ff60916ac23fca32aab00fef025c4be3fb4e9d4af4fe996620bb3f979d9fae4fde6c29eb53f7225932d0fd6c2320b13f4b6a64abcfcce8746ac3f1354eb2a0fc2c6d5ea73ef218b0a90fb84aed8a23ecfe7f4a80fad6721e9d3eacb00ca70fa6a92fc9a3e7ecce725cf9d5cb92963e4f365fa48f915bf38913e1dab4d234f825aaf28b3df4b3fda24f77db336873dc9cf61214f6a2fc9e823d92458d200f5ed2a947e3d63b75c9f0f4fd9530793d2688a19dcf3cee982733ce6b9901c8f2fb23b06f3c8813969acf1af7fc2693c4080f7998f08b10ae643c13988e18cefd09824613bc34109978ee86b8065c3b7ef654968ecdcaf66563afef89f14ceb1344c2503a9c423a938e9c9d56e4c3a3151e7124e7b320c64639a52f3b90ce63170e6423922fb938f8e41bb6303d38aef0a10e8e0cb0f363637efdd0f0d0dd87d24c3037160b810b8da60d59c2b36118f290a0d5f80e562534db8957088d093b1a41f339ac3c6074c828404e18314911c7058bdf47706122dc9cd9403caa9140680b233333350180000000000
private def wheel47 : ℕ := 614889782588491410

private theorem prim47 : wheel47 = primorial 47 := by decide +kernel
private theorem divides_large : wheel47 ∣ Medium.wheel := by decide +kernel

private theorem compositeness {n u : ℕ} (hl : 47<n) (hu : n≤1999) (hw : wheel47 ∣ u)
    (hg : n.gcd u=1) : n.Prime := by
  by_contra h
  have hp := Nat.minFac_prime (show n≠1 by omega)
  have hs := Nat.minFac_sq_le_self (show 0<n by omega) h
  have hlow : n.minFac≤47 := by
    by_contra! hmin
    have bound : 48^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at bound
    omega
  have hd : n.minFac ∣ wheel47 := by rw [prim47]; exact hp.dvd_primorial_iff.mpr hlow
  have h1 := Nat.dvd_gcd (Nat.minFac_dvd n) (hd.trans hw)
  rw [hg] at h1
  exact hp.ne_one (Nat.dvd_one.mp h1)

private def candidate (n : ℕ) : Bool :=
  if n≤47 then decide n.Prime else decide (n.gcd wheel47=1)

private theorem candidate_prime {n : ℕ} (hu : n≤1999) : candidate n ↔ n.Prime := by
  unfold candidate
  split
  · simp
  · rename_i h
    simp only [decide_eq_true_eq]
    refine ⟨compositeness (by omega) hu dvd_rfl,fun hp ↦ ?_⟩
    have hd : wheel47 ∣ Nat.factorial 47 := by decide +kernel
    exact (hp.coprime_factorial_of_lt (by omega : 47<n)).of_dvd_right hd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem bit_table : ∀ n∈range 2000, bits.testBit n = candidate n := by decide +kernel

public theorem good_bits {n : ℕ} (hn : n≤1999) : bits.testBit n = Medium.good n := by
  rw [bit_table n (mem_range.mpr (by omega))]
  apply Bool.eq_iff_iff.mpr
  rw [candidate_prime hn]
  refine ⟨Medium.good_prime,fun h ↦ ?_⟩
  by_cases hl : n≤1201
  · simpa [Medium.good,hl] using h
  · have hg : n.gcd Medium.wheel=1 := by simpa [Medium.good,hl] using h
    exact compositeness (by omega) hn divides_large hg

private def scanBits : ℕ→ℕ→ℕ→ℕ→ℕ×ℕ
  | 0,_,c,h => (c,h)
  | k+1,t,c,h => if bits.testBit (t+1) then scanBits k (t+1) (c+1) (h+cost (t+1))
    else scanBits k (t+1) c h

private def value (n : ℕ) : ℕ×ℕ :=
  let k := n/16
  let a := (anchors >>> (42*k)) % (2^42)
  scanBits (n%16) (k*16) (a%512) (a/512)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem increments : ∀ n∈range 1999, value (n+1) =
    if bits.testBit (n+1) then ((value n).1+1,(value n).2+cost (n+1)) else value n := by
  decide +kernel

def stats (n : ℕ) : Row :=
  if n≤1999 then ⟨n,(value n).1,(value n).2⟩ else ⟨n,count n,moment n⟩

@[simp] theorem stats_x (n : ℕ) : (stats n).x = n := by
  unfold stats
  split <;> rfl

theorem stats_valid (n : ℕ) : (stats n).Valid := by
  by_cases h : n≤1999
  · have check (k : ℕ) (hb : k≤1999) : (⟨k,(value k).1,(value k).2⟩:Row).Valid := by
      induction k with
      | zero => exact zero_valid
      | succ k ih =>
        refine valid_step (a:=⟨k,(value k).1,(value k).2⟩) (ih (by omega)) ?_
        have st := increments k (mem_range.mpr (by omega))
        rw [good_bits hb] at st
        simp only [checkStep,Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left,
          Medium.scan,Prod.mk.eta,decide_eq_true_eq]
        split <;> simp_all
    simpa [stats,h] using check n h
  · simp [stats,h,Row.Valid]

end ErdosSuranyi708.GeometricSieve.Small

namespace ErdosSuranyi708.GeometricSieve
open Finset

private def exactOdd (L y : ℕ) : ℕ :=
  ∑ p ∈ y.primesLE.erase 2, ∑ j ∈ Ico 1 ((Nat.log p L)+1), L / p^j

private theorem exactOdd_eq (L y : ℕ) : exactOdd L y = oddUnits L y := by
  apply sum_congr rfl
  intro p hp
  exact (Nat.factorization_factorial (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp))
    (Nat.lt_succ_self (Nat.log p L))).symm

private theorem odd_mono {L V y z : ℕ} (hLV : L ≤ V) (hyz : y ≤ z) :
    oddUnits L y ≤ oddUnits V z := by
  unfold oddUnits
  refine (sum_le_sum fun p (_ : p ∈ y.primesLE.erase 2) ↦ ?_).trans
    (sum_le_sum_of_subset (Finset.erase_subset_erase 2 (Nat.primesLE_mono hyz)))
  exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial hLV) p

private def upperOdd (v h : ℕ) := if v ≤ 118 then exactOdd v h else v*(Small.stats h).h/Medium.scale

private theorem upperOdd_spec (v h : ℕ) : oddUnits v h ≤ upperOdd v h := by
  unfold upperOdd
  split
  · exact (exactOdd_eq _ _).ge
  · simp only [(Small.stats_valid h).2,Small.stats_x]
    exact Medium.odd_le v h

private def leaf (u v l h : ℕ) : Bool :=
  let N := u-(Small.stats h).c
  let Q := upperOdd v h
  let a := (Small.stats v).c-(Small.stats l).c
  let b := (Small.stats (v/2)).c-(Small.stats l).c
  ((List.range 7).any fun d ↦ decide (Q+(a+b)*2^(d+1) ≤ (d+2)*N)) &&
    ((List.range 7).any fun d ↦ decide (
      2^(Nat.log 2 v+1)*Q + 2^(Nat.log 2 v)*(2*a+b)*2^(d+1) + 2*profileSum N v d ≤
        2^(Nat.log 2 v+1)*(d+2)*N))

private lemma leaf_sound {u v l h : ℕ} (key : leaf u v l h = true)
    {L y : ℕ} (hu : u ≤ L) (hv : L ≤ v) (hl : l ≤ y) (hh : y ≤ h) : TerminalBounds L y := by
  let N := u-(Small.stats h).c
  let Q := upperOdd v h
  let a := (Small.stats v).c-(Small.stats l).c
  let b := (Small.stats (v/2)).c-(Small.stats l).c
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp key
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h₁
  obtain ⟨e,_,he⟩ := List.any_eq_true.mp h₂
  refine ⟨N,v,Q,a,b,?_,hv,?_,?_,?_,⟨d,?_⟩,⟨e,?_⟩⟩
  · dsimp only [N]
    simp only [(Small.stats_valid h).1,Small.stats_x]
    exact tsub_le_tsub hu ((Nat.monotone_primeCounting hh).trans (Medium.pi_le h))
  · exact (odd_mono hv hh).trans (upperOdd_spec ..)
  · dsimp only [a]
    simp only [(Small.stats_valid v).1,(Small.stats_valid l).1,Small.stats_x]
    exact (tsub_le_tsub (Nat.monotone_primeCounting hv) (Nat.monotone_primeCounting hl)).trans
      (Medium.pi_diff_le v l)
  · dsimp only [b]
    simp only [(Small.stats_valid (v/2)).1,(Small.stats_valid l).1,Small.stats_x]
    exact (tsub_le_tsub (Nat.monotone_primeCounting (Nat.div_le_div_right hv))
      (Nat.monotone_primeCounting hl)).trans (Medium.pi_diff_le (v/2) l)
  · unfold inactiveBound
    exact of_decide_eq_true hd
  · unfold activeBound
    exact of_decide_eq_true he

private def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, u, v, l₀, h₀ =>
    let l := max l₀ (u/3+1)
    let h := min h₀ v
    if h < l || (Small.stats h).c = (Small.stats (l-1)).c then true
    else if leaf u v l h then true
    else if 7*(h-l) < 10*(v-u) ∨ h=l then
      let m := (u+v)/2
      check fuel u m l h && check fuel (m+1) v l h
    else
      let m := (l+h)/2
      check fuel u v l m && check fuel u v (m+1) h

private lemma check_sound (fuel u v l₀ h₀ : ℕ) (key : check fuel u v l₀ h₀)
    {L y : ℕ} (hp : y.Prime) (hy : y ≤ L) (h3 : L < 3*y)
    (hu : u ≤ L) (hv : L ≤ v) (hl : l₀ ≤ y) (hh : y ≤ h₀) : TerminalBounds L y := by
  induction fuel generalizing u v l₀ h₀ with
  | zero => simp [check] at key
  | succ fuel ih =>
    let l := max l₀ (u/3+1)
    let h := min h₀ v
    have yl : l ≤ y := max_le hl (by omega)
    have yh : y ≤ h := le_min hh (hy.trans hv)
    have no : ¬ (h.primeCounting = (l-1).primeCounting) := by
      have hsub : (l-1).primesLE ⊆ h.primesLE := Nat.primesLE_mono (by omega)
      have hss : (l-1).primesLE ⊂ h.primesLE := by
        apply Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
        intro eq
        have pM := eq.symm ▸ (Nat.mem_primesLE.mpr ⟨yh,hp⟩)
        have := Nat.le_of_mem_primesLE pM
        have : 0 < l := by dsimp [l]; omega
        omega
      simpa only [← Nat.primesLE_card_eq_primeCounting] using (card_lt_card hss).ne'
    unfold check at key
    change (if h < l || (Small.stats h).c = (Small.stats (l-1)).c then true else _) = true at key
    have noc : ¬(Small.stats h).c = (Small.stats (l-1)).c := by
      simp only [(Small.stats_valid h).1,(Small.stats_valid (l-1)).1,Small.stats_x]
      intro e
      have hπ := Medium.pi_diff_le h (l-1)
      rw [e,Nat.sub_self] at hπ
      exact no (le_antisymm (by omega) (Nat.monotone_primeCounting (by omega)))
    have hn : ¬ h < l := by omega
    simp only [hn,noc,decide_false,Bool.false_or,Bool.false_eq_true,ite_false] at key
    split at key
    · rename_i hk
      exact leaf_sound hk hu hv yl yh
    · split at key
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp key
        rcases le_or_gt L ((u+v)/2) with hL|hL
        · exact ih _ _ _ _ left hu hL yl yh
        · exact ih _ _ _ _ right (by omega) hv yl yh
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp key
        rcases le_or_gt y ((l+h)/2) with p|p
        · exact ih _ _ _ _ left hu hv yl p
        · exact ih _ _ _ _ right hu hv (by omega) yh

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem small_check : check 28 2 1999 2 1999 = true := by decide +kernel

/-- Both integer bounds hold for every eligible prime cutoff below length 2000. -/
public theorem small_terminal {L y : ℕ} (hL : L < 2000) (hp : y.Prime) (hy : y ≤ L)
    (h3 : L < 3*y) : TerminalBounds L y :=
  check_sound 28 2 1999 2 1999 small_check hp hy h3 (hp.two_le.trans hy)
    (by omega) hp.two_le (by omega)

end ErdosSuranyi708.GeometricSieve
