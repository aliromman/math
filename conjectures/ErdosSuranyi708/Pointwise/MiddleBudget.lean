module

public import conjectures.ErdosSuranyi708.Pointwise.PrimeMoment
public import conjectures.ErdosSuranyi708.Pointwise.LargeEndpoint

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve
open Finset Real

private noncomputable def d : ℝ := 12 * log 2
private def gapUnits (p : ℕ) := 384 - (p^32).log2
private noncomputable def defect (p : ℕ) : ℝ := gapUnits p / 384
private def units (p : ℕ) := gapUnits p * 100000 / (p-1) + 1

def calibrationCandidate (p : ℕ) : Bool :=
  if p≤64 then decide p.Prime else decide (p.Coprime (Nat.factorial 64))

private theorem candidate_prime {p : ℕ} (hp : p.Prime) : calibrationCandidate p := by
  by_cases h : p≤64
  · simp [calibrationCandidate,h,hp]
  · simp only [calibrationCandidate,h,ite_false,decide_eq_true_eq]
    exact hp.coprime_factorial_of_lt (by omega)

def calibrationBlock (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => if calibrationCandidate a then f a else 0
  | j+1 => calibrationBlock f a j + calibrationBlock f (a+2^j) j

private theorem block_eq (f : ℕ → ℕ) (a j : ℕ) :
    calibrationBlock f a j = ∑ i ∈ range (2^j), if calibrationCandidate (a+i) then f (a+i) else 0 := by
  induction j generalizing a with
  | zero => simp [calibrationBlock]
  | succ j ih => simp [calibrationBlock,pow_succ,Nat.mul_two,sum_range_add,ih,Nat.add_assoc]

private theorem calibrated (f : ℕ → ℕ) : (∑p∈(4096:ℕ).primesLE, f p) ≤ calibrationBlock f 0 12 := by
  rw [block_eq]
  simp only [Nat.zero_add,←sum_filter]
  apply sum_le_sum_of_subset
  intro p hp
  obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
  have hn : p≠4096 := by
    rintro rfl
    exact (by decide : (2:ℕ)≠4096) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by decide))
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),candidate_prime hp⟩

/-- The same prime sieve bounds any nonnegative sum over a shorter prefix. -/
theorem odd_calibration (f : ℕ → ℕ) {m j : ℕ} (hm : m<2^j) :
    ∑ p∈m.primesLE.erase 2, f p ≤ calibrationBlock
      (fun p ↦ if 2<p ∧ p≤m then f p else 0) 0 j := by
  rw [block_eq]
  simp only [Nat.zero_add]
  let P := m.primesLE.erase 2
  have hs : P ⊆ range (2^j) := fun p hp ↦ mem_range.mpr
    ((Nat.le_of_mem_primesLE (mem_of_mem_erase hp)).trans_lt hm)
  calc
    _ = ∑ p∈P, (if calibrationCandidate p then (if 2<p ∧ p≤m then f p else 0) else 0) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hn,hq⟩ := mem_erase.mp hp
      obtain ⟨hl,pp⟩ := Nat.mem_primesLE.mp hq
      simp only [candidate_prime pp,ite_true,and_self,show 2<p ∧ p≤m from ⟨by have := pp.two_le; omega,hl⟩]
    _ ≤ _ := sum_le_sum_of_subset hs

private theorem calibration :
    (∑ p ∈ (4096:ℕ).primesLE, gapUnits p) ≤ 31104 ∧
    (∑ p ∈ (4096:ℕ).primesLE.erase 2, units p) ≤ 50304000 := by
  have he : (∑p∈(4096:ℕ).primesLE.erase 2,units p) =
      ∑p∈(4096:ℕ).primesLE, if p≠2 then units p else 0 := by
    rw [←sum_filter, filter_ne']
  rw [he]
  refine ⟨(calibrated gapUnits).trans ?_, (calibrated _).trans ?_⟩ <;>
    set_option maxRecDepth 8192 in
    set_option maxHeartbeats 0 in
    decide +kernel

private theorem d_bounds : 8.317 ≤ d ∧ d ≤ 8.318 := by
  unfold d
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]

private theorem defect_cost {p : ℕ} (hp : 0<p) : d ≤ log p + d*defect p := by
  let j := (p^32).log2
  have hl : (2:ℕ)^j ≤ p^32 := (Nat.le_log2 (pow_ne_zero 32 hp.ne')).mp le_rfl
  have hh := log_le_log (by positivity : (0:ℝ)<2^j) (show (2:ℝ)^j ≤ (p:ℝ)^32 by exact_mod_cast hl)
  rw [log_pow,log_pow] at hh
  have hj : (384:ℝ) ≤ gapUnits p + (j:ℝ) := by
    exact_mod_cast (show 384 ≤ gapUnits p + j by dsimp [gapUnits,j]; omega)
  have hc := mul_le_mul_of_nonneg_left hj (log_nonneg (by norm_num : (1:ℝ)≤2))
  unfold d defect
  norm_num1 at hh
  linarith only [hc,hh]

private theorem defect_zero {p : ℕ} (hp : 4096 ≤ p) : defect p = 0 := by
  have hh : (2:ℕ)^384 ≤ p^32 := by
    calc
      _ = 4096^32 := by rw [show (384:ℕ)=12*32 by decide,pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left hp _
  have hl := (Nat.le_log2 (n:=p^32) (by positivity)).mpr hh
  simp [defect,gapUnits,Nat.sub_eq_zero_of_le hl]

private theorem count_calibration (P : Finset ℕ) (hP : ∀ p∈P, p.Prime) :
    ∑ p∈P, defect p ≤ 81 := by
  let T := P.filter (· ≤ 4096)
  have he : (∑p∈T,defect p) = ∑p∈P,defect p := sum_subset (filter_subset ..)
    (fun p hp hn ↦ defect_zero (by have : ¬p≤4096 := fun h ↦ hn (mem_filter.mpr ⟨hp,h⟩); omega))
  have hs : T ⊆ (4096:ℕ).primesLE := fun p hp ↦ Nat.mem_primesLE.mpr
    ⟨(mem_filter.mp hp).2,hP _ (mem_filter.mp hp).1⟩
  have hn := (sum_le_sum_of_subset (f:=gapUnits) hs).trans calibration.1
  rw [←he]
  simp only [defect,←sum_div,←Nat.cast_sum]
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast hn)

private theorem moment_calibration (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ p≠2) :
    ∑ p∈P, defect p/((p:ℝ)-1) ≤ 1.31 := by
  let T := P.filter (· ≤ 4096)
  have he : (∑p∈T,defect p/((p:ℝ)-1)) = ∑p∈P,defect p/((p:ℝ)-1) :=
    sum_subset (filter_subset ..) fun p hp hn ↦ by
      rw [defect_zero (show 4096≤p by have : ¬p≤4096 := fun h ↦ hn (mem_filter.mpr ⟨hp,h⟩); omega),zero_div]
  have hs : T ⊆ (4096:ℕ).primesLE.erase 2 := by
    intro p hp
    obtain ⟨hpP,hl⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨(hP _ hpP).2,Nat.mem_primesLE.mpr ⟨hl,(hP _ hpP).1⟩⟩
  have hn := (sum_le_sum_of_subset (f:=units) hs).trans calibration.2
  have term (p : ℕ) (hp : p∈T) : defect p/((p:ℝ)-1) ≤ (units p:ℝ)/38400000 := by
    have h := ((hP _ (mem_filter.mp hp).1).1).one_lt
    have hpos : (1:ℝ)<p := by exact_mod_cast h
    have hu : gapUnits p * 100000 ≤ units p * (p-1) := by
      simpa [units,Nat.mul_comm] using (Nat.lt_mul_div_succ (gapUnits p*100000) (show 0<p-1 by omega)).le
    have hu' : (gapUnits p:ℝ)*100000 ≤ (units p:ℝ)*((p:ℝ)-1) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h.le, Nat.cast_one] using
        (Nat.cast_le.mpr hu : ((gapUnits p*100000:ℕ):ℝ)≤((units p*(p-1):ℕ):ℝ))
    unfold defect
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    linarith only [hu']
  have hh := sum_le_sum term
  rw [←sum_div,←Nat.cast_sum] at hh
  rw [←he]
  apply hh.trans
  apply (div_le_iff₀ (by norm_num)).mpr
  norm_num1
  exact_mod_cast hn

theorem count_from_theta (m : ℕ) : (m.primeCounting:ℝ) ≤ (m:ℝ)/6+81 := by
  have h := sum_le_sum (s:=m.primesLE) fun p hp ↦ defect_cost (Nat.prime_of_mem_primesLE hp).pos
  rw [sum_add_distrib, ←mul_sum, sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting,
    ←Chebyshev.theta_eq_sum_primesLE_log] at h
  have hT := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) m)
  have he : log (4:ℝ) = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  rw [he] at hT
  have hd : 0 < d := by linarith [d_bounds.1]
  have hc := mul_le_mul_of_nonneg_left (count_calibration m.primesLE (fun _ ↦ Nat.prime_of_mem_primesLE)) hd.le
  apply le_of_mul_le_mul_left (a:=d) _ hd
  unfold d at *
  linarith only [h,hT,hc]

noncomputable def roughBase (L : ℕ) : ℝ :=
  ((L.primeCounting-(L/3).primeCounting:ℕ):ℝ) +
    (((L/2).primeCounting-(L/3).primeCounting:ℕ):ℝ)/2

/-- The same factorial pays for odd valuations below the cutoff and prime logarithms above it. -/
private theorem coupled_budget {L : ℕ} (hL : 9216≤L) :
    d*(oddUnits L (L/3):ℝ) + (2/3)*log ((L/3:ℕ):ℝ)*roughBase L ≤
      (1.31*d-log 2)*(L:ℝ) + L*log L-L+1+2*log L+log 2 := by
  let m := L/3
  let O := m.primesLE.erase 2
  let E := L.primesLE \ m.primesLE
  let F := L.factorial.factorization
  let g (p : ℕ) := (F p:ℝ)*log p
  have hd : 0≤d := by linarith [d_bounds.1]
  have hO (p : ℕ) (hp : p∈O) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primesLE (mem_of_mem_erase hp),(mem_erase.mp hp).1⟩
  have cost (p : ℕ) (hp : p∈O) : d*(F p:ℝ) ≤ g p + (d*L)*(defect p/((p:ℝ)-1)) := by
    have pp := (hO p hp).1
    have hh := mul_le_mul_of_nonneg_right (defect_cost pp.pos) (Nat.cast_nonneg (α:=ℝ) (F p))
    have hr := mul_le_mul_of_nonneg_left (valuation_budget_le pp L)
      (mul_nonneg hd (by dsimp [defect]; positivity : 0≤defect p))
    dsimp only [g,F]
    dsimp only [F] at hh
    simp only [div_eq_mul_inv, one_mul] at hr ⊢
    linarith only [hh,hr]
  have hs := sum_le_sum cost
  rw [←mul_sum,sum_add_distrib,←mul_sum, ←Nat.cast_sum] at hs
  have hc := mul_le_mul_of_nonneg_left (moment_calibration O hO)
    (mul_nonneg hd (Nat.cast_nonneg (α:=ℝ) L))
  have hsub : m.primesLE ⊆ L.primesLE := Nat.primesLE_mono (Nat.div_le_self ..)
  have h₂ : 2∈m.primesLE := Nat.mem_primesLE.mpr ⟨by dsimp [m]; omega,Nat.prime_two⟩
  have hf := sum_sdiff hsub (f:=g)
  have htwo := sum_erase_add m.primesLE g h₂
  have htotal : (∑p∈O,g p) + g 2 + ∑p∈E,g p = log (L.factorial:ℝ) := by
    dsimp [O,E]
    rw [htwo,add_comm,hf]
    exact factorial_log_sum L
  have hlog : 0 ≤ log (m:ℝ) := log_nonneg (by exact_mod_cast (show 1≤m by dsimp [m]; omega))
  have hE := sum_le_sum (s:=E) (f:=fun _ ↦ log (m:ℝ)) (g:=g) fun p hp ↦ by
    obtain ⟨hpL,hpm⟩ := mem_sdiff.mp hp
    have pp := Nat.prime_of_mem_primesLE hpL
    have hlt : m<p := by by_contra! h; exact hpm (Nat.mem_primesLE.mpr ⟨h,pp⟩)
    have hF : 1 ≤ F p := (pp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
      (by simpa using pp.dvd_factorial.mpr (Nat.le_of_mem_primesLE hpL))
    have hl := log_le_log (by exact_mod_cast (show 0<m by omega)) (by exact_mod_cast hlt.le : (m:ℝ)≤p)
    exact hl.trans (le_mul_of_one_le_left (log_natCast_nonneg p) (by exact_mod_cast hF))
  rw [sum_const,nsmul_eq_mul,show E.card=L.primeCounting-m.primeCounting by
    simp [E,card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting]] at hE
  have har : (2/3)*roughBase L ≤ ((L.primeCounting-m.primeCounting:ℕ):ℝ) := by
    have hh : (((L/2).primeCounting-m.primeCounting:ℕ):ℝ) ≤ ((L.primeCounting-m.primeCounting:ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.div_le_self ..)) _)
    unfold roughBase
    dsimp only [m] at *
    linarith
  have hh := mul_le_mul_of_nonneg_right har hlog
  have hv := factorial_digit_error Nat.prime_two (show 0<L by omega)
  norm_num only [Nat.cast_ofNat, sub_self, Nat.cast_one, show (2:ℝ)-1=1 by norm_num,div_one] at hv
  have upper := (log_factorial_bounds L (by omega)).2
  change d*(oddUnits L m:ℝ) ≤ _ at hs
  change _ + (F 2:ℝ)*log 2 + _ = _ at htotal
  dsimp only [F,m] at *
  linarith only [hs,hc,htotal,hE,hh,hv,upper]


/-- The logarithmic budget has constant coefficients throughout the middle range. -/
theorem normalized_budget {L : ℕ} (hl : 9216≤L) (hu : L≤9000000) :
    let z := log ((L/3:ℕ):ℝ)
    (oddUnits L (L/3):ℝ)+0.08*z*roughBase L ≤ (1.241+0.121*z)*L := by
  let m := L/3
  let z := log (m:ℝ)
  have hm : 3072≤m := by dsimp [m]; omega
  have hz : 0≤z := log_nonneg (by exact_mod_cast (show 1≤m by omega))
  have hL : (9216:ℝ)≤L := by exact_mod_cast hl
  have hpos : (0:ℝ)<L := by linarith
  have hlog := log_le_log hpos (show (L:ℝ)≤2^24 by exact_mod_cast (show L≤2^24 by omega))
  rw [log_pow] at hlog
  norm_num1 at hlog
  have hb : log (L:ℝ) ≤ 17 := by linarith [log_two_lt_d9]
  have hr : (L:ℝ) ≤ (193/64)*(m:ℝ) := by
    have hh : 64*L ≤ 193*m := by dsimp [m]; omega
    have hh' : (64:ℝ)*L ≤ 193*m := by exact_mod_cast hh
    linarith
  have hlog' := log_le_log hpos hr
  rw [log_mul (by norm_num) (by exact_mod_cast (show m≠0 by omega))] at hlog'
  have ht := log_le_log (by norm_num : (0:ℝ)<(193/64)^5)
    (by norm_num : (193/64:ℝ)^5 ≤ 2^8)
  rw [log_pow,log_pow] at ht
  norm_num1 at ht
  have hlz : log (L:ℝ) ≤ z+1.11 := by dsimp only [z]; linarith [log_two_lt_d9]
  have hrL := mul_le_mul_of_nonneg_right hlz hpos.le
  have htot := coupled_budget hl
  change d*_+(2/3)*z*_ ≤ _ at htot
  have hdc : d*0.121 ≥ 1 := by linarith [d_bounds.1]
  have hdd : d*0.08 ≤ 2/3 := by linarith [d_bounds.2]
  have hconst : (1.31*d-log 2)+0.114 ≤ d*1.241 := by linarith [d_bounds.2,log_two_gt_d9]
  have hzc := mul_le_mul_of_nonneg_right hdc (mul_nonneg hz hpos.le)
  have hcc := mul_le_mul_of_nonneg_right hconst hpos.le
  have hv : 0≤roughBase L := by dsimp [roughBase]; positivity
  have hvc := mul_le_mul_of_nonneg_right hdd (mul_nonneg hz hv)
  apply le_of_mul_le_mul_left (a:=d) _ (by linarith [d_bounds.1])
  change d*((oddUnits L m:ℝ)+0.08*z*roughBase L) ≤ d*((1.241+0.121*z)*L)
  dsimp only [m] at *
  linarith only [htot,hrL,hzc,hvc,hcc,hb,hL,log_two_lt_d9]

end ErdosSuranyi708.GeometricSieve
