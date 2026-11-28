module

public import conjectures.ErdosSuranyi708.Pointwise.SmallEndpoint
public meta import conjectures.ErdosSuranyi708.Pointwise.MediumBounds
public meta import Lean.Elab.Command

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve.Medium

/-- Four bits per residue give the distance to the next residue coprime to 210. -/
def packedGaps : ℕ := 949029633849274441179326850566877224489437436430170341229421292113017502616081697885041390372507231675893508255106488655351381839831571957314785404311995344598246601311940199937990965834380723949265688880050054851757579771095772461669789677173453851041
def digit (r : ℕ) : ℕ := (packedGaps >>> (4*r)) % 16
def gap (t : ℕ) := if t < 1201 then 1 else digit (t%210)

private theorem table : ∀ r : Fin 210, 0 < digit r ∧ digit r ≤ 10 ∧
    ∀ i : Fin 10, 0 < i.val → i.val < digit r → ¬(r.val+i.val).Coprime 210 := by
  set_option maxRecDepth 10000 in decide +kernel

private theorem gap_pos (t : ℕ) : 0 < gap t := by
  unfold gap
  split
  · decide
  · exact (table ⟨t%210,Nat.mod_lt _ (by decide)⟩).1

private theorem good_before {t i : ℕ} (hi : 0 < i) (hlt : i < gap t) : good (t+i) = false := by
  by_cases ht : t < 1201
  · simp [gap,ht] at hlt
    omega
  · rw [gap,ite_eq_right ht] at hlt
    obtain ⟨_,hd,hs⟩ := table ⟨t%210,Nat.mod_lt _ (by decide)⟩
    have hnc := hs ⟨i,by exact hlt.trans_le hd⟩ hi hlt
    have he : (t%210+i).gcd 210 = (t+i).gcd 210 := ((Nat.mod_modEq t 210).add_right i).gcd_eq
    have hn : 1201 < t+i := by omega
    have hwd : 210 ∣ wheel := by decide +kernel
    have hcop : ¬(t+i).gcd wheel = 1 := by
      intro h
      have : (t+i).Coprime 210 := (show (t+i).Coprime wheel from h).of_dvd_right hwd
      exact hnc (he.trans this)
    simp [good,hn.not_ge,hcop]

private theorem scan_drop (m k t c h : ℕ) (bad : ∀ i, 0 < i → i ≤ m → good (t+i)=false) :
    scan (m+k) t c h = scan k (t+m) c h := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add,scan,bad 1 (by decide) (by omega)]
    simp only [Bool.false_eq_true,ite_false]
    have hh (i : ℕ) (hi : 0 < i) (hle : i ≤ m) : good (t+1+i)=false := by
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using bad (1+i) (by omega) (by omega)
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (t+1) hh

def candidate (t : ℕ) : Bool := if t ≤ 1201 then Small.bits.testBit t else good t

private theorem candidate_eq (t : ℕ) : candidate t = good t := by
  by_cases ht : t ≤ 1201
  · simpa only [candidate,ht,ite_true] using Small.good_bits (n := t) (by omega)
  · simp [candidate,ht]

/-- Skip the certified composite residues before the next possible contribution. -/
def jumpScan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _,c,h => (c,h)
  | fuel+1,k,t,c,h =>
    let d := gap t
    if k < d then (c,h)
    else if candidate (t+d) then jumpScan fuel (k-d) (t+d) (c+1) (h+cost (t+d))
    else jumpScan fuel (k-d) (t+d) c h

private theorem jumpScan_eq (fuel k t c h : ℕ) (hk : k ≤ fuel) :
    jumpScan fuel k t c h = scan k t c h := by
  induction fuel generalizing k t c h with
  | zero => simp [show k=0 by omega,jumpScan,scan]
  | succ fuel ih =>
    set d := gap t
    have hd : 0 < d := gap_pos _
    by_cases hlt : k < d
    · have he := scan_drop k 0 t c h (fun i hi hlo ↦ good_before hi (hlo.trans_lt hlt))
      have hlt' : k < gap t := hlt
      simpa [jumpScan,hlt',scan] using he.symm
    · let m := d-1
      let r := k-d
      have hmk : m+(r+1)=k := by dsimp only [m,r]; omega
      have htd : t+m+1=t+d := by dsimp only [m]; omega
      have hr : r ≤ fuel := by dsimp only [r]; omega
      have he := scan_drop m (r+1) t c h (fun i hi hlo ↦ good_before hi (by change i < d; dsimp only [m] at hlo; omega))
      rw [hmk,scan,htd] at he
      rw [jumpScan]
      change (if k < d then _ else _) = _
      rw [ite_eq_right hlt,he,candidate_eq]
      split <;> apply ih <;> exact hr

def fastStep (a b : Row) : Bool :=
  decide (a.x ≤ b.x) && decide (jumpScan (b.x-a.x) (b.x-a.x) a.x a.c a.h = (b.c,b.h))

def Grid.fastCheck : Grid → Row → Row → Bool
  | .leaf,a,b => fastStep a b
  | .node l s r,a,b => l.fastCheck a s && r.fastCheck s b

theorem Grid.fastCheck_eq (g : Grid) (a b : Row) : g.fastCheck a b = g.check a b := by
  induction g generalizing a b with
  | leaf => simp only [Grid.fastCheck,Grid.check,fastStep,checkStep,jumpScan_eq _ _ _ _ _ le_rfl]
  | node l s r il ir => simp only [Grid.fastCheck,Grid.check,il,ir]

end ErdosSuranyi708.GeometricSieve.Medium

namespace ErdosSuranyi708.GeometricSieve.Medium

theorem join_check {g h : Grid} {a b c : Row} (hg : g.check a b) (hh : h.check b c) :
    (Grid.node g b h).check a c := by simp only [Grid.check,hg,hh,Bool.and_self]

meta section
open Lean Elab Command

def endpoints (limit : ℕ) : Array ℕ := Id.run do
  let mut points := #[0, limit]
  -- Intermediate prefix values limit the length of each kernel reduction.
  for j in [1:limit/1024+1] do points := points.push (j*1024)
  let mut u := 2000
  for _ in [0:limit] do
    if limit ≤ u then break
    let v := min (limit-1) (u+u/100)
    points := points ++ #[v, v/2, u/3, 2*v/5, 2*u/5, u/2]
    u := v+1
  return points.qsort (· < ·)

/-- Compute candidate data. Each interval between its rows is checked separately in the kernel. -/
def rows (limit : ℕ) : Array Row := Id.run do
  let mut active : ByteArray := ⟨Array.replicate (limit+1) 1⟩
  active := (active.set! 0 0).set! 1 0
  for p in [2:1202] do
    if active[p]! ≠ 0 then
      for j in [p:(limit/p)+1] do
        active := active.set! (p*j) 0
  let mut result := #[⟨0,0,0⟩]
  let mut prev := 0
  let mut count := 0
  let mut h := 0
  for x in endpoints limit do
    if prev < x then
      for j in [prev+1:x+1] do
        if active[j]! ≠ 0 then
          count := count+1
          h := h+cost j
      result := result.push ⟨x,count,h⟩
      prev := x
  return result

def groups (xs : Array Row) (limit : ℕ) : Array (Row × Array Row × Row) := Id.run do
  let mut result := #[]
  let mut lo := xs[0]!
  let mut cut := 8192
  let mut interior := #[]
  for r in xs.extract 1 xs.size do
    if cut ≤ r.x || r.x = limit then
      result := result.push (lo,interior,r)
      cut := r.x+8192
      lo := r
      interior := #[]
    else
      interior := interior.push r
  return result

def quoteRow (r : Row) : CommandElabM Term :=
  `(Row.mk $(quote r.x) $(quote r.c) $(quote r.h))

/-- Quote a balanced tree. The kernel checks all data in its leaves. -/
def quoteRows (xs : Array Row) : ℕ → ℕ → ℕ → CommandElabM Term
  | 0, _, _ => `(Grid.leaf)
  | k+1, lo, hi => do
    if hi ≤ lo then return ← `(Grid.leaf)
    let m := (lo+hi)/2
    let left ← quoteRows xs k lo m
    let right ← quoteRows xs k (m+1) hi
    let v ← quoteRow xs[m]!
    `(Grid.node $left $v $right)

def joinPieces (gs : Array (Row × Array Row × Row)) : ℕ → ℕ → ℕ → CommandElabM (Term × Term)
  | 0, lo, _ => pure (mkIdent (.mkSimple s!"piece{lo}"),mkIdent (.mkSimple s!"part{lo}"))
  | k+1, lo, hi => do
    if hi ≤ lo+1 then return (mkIdent (.mkSimple s!"piece{lo}"),mkIdent (.mkSimple s!"part{lo}"))
    let m := (lo+hi)/2
    let (l,hl) ← joinPieces gs k lo m
    let (r,hr) ← joinPieces gs k m hi
    let b ← quoteRow gs[m]!.1
    return (← `(Grid.node $l $b $r), ← `(join_check $hl $hr))

elab "generate_medium_grid " limit:num : command => do
  let maximum := limit.getNat
  let gs := groups (rows maximum) maximum
  for i in [0:gs.size] do
    let (a,interior,b) := gs[i]!
    let piece := mkIdent (.mkSimple s!"piece{i}")
    let checked := mkIdent (.mkSimple s!"part{i}")
    let grid ← quoteRows interior (interior.size.log2+1) 0 interior.size
    let as ← quoteRow a
    let bs ← quoteRow b
    elabCommand (← `(def $piece : Grid := $grid))
    elabCommand (← `(private theorem $checked : Grid.check $piece $as $bs = true := by
      rw [← Grid.fastCheck_eq]
      decide +kernel))
  let (grid,checked) ← joinPieces gs (gs.size.log2+1) 0 gs.size
  let samplesId := mkIdent `samples
  let proofId := mkIdent `samples_valid
  elabCommand (← `(def $samplesId : Grid := $grid))
  elabCommand (← `(theorem $proofId : Grid.Valid $samplesId := (Grid.valid_of_check _ zero_valid $checked).2))


end

end ErdosSuranyi708.GeometricSieve.Medium
