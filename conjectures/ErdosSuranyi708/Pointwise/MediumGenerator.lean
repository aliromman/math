module

public import conjectures.ErdosSuranyi708.Pointwise.SmallEndpoint
public meta import conjectures.ErdosSuranyi708.Pointwise.MediumBounds
public meta import Lean.Elab.Command

@[expose] public section

namespace ErdosSuranyi708.GeometricSieve.Medium
def quick (t : ℕ) : Bool := if t≤1201 then Small.bits.testBit t else good t

private theorem quick_eq (t : ℕ) : quick t = good t := by
  by_cases h : t≤1201
  · simpa only [quick,h,ite_true] using Small.good_bits (n:=t) (by omega)
  · simp [quick,h]

def quickScan : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, c, h => (c,h)
  | k+1, t, c, h => if quick (t+1) then quickScan k (t+1) (c+1) (h+cost (t+1))
    else quickScan k (t+1) c h

private theorem quickScan_eq (k t c h : ℕ) : quickScan k t c h = scan k t c h := by
  induction k generalizing t c h with
  | zero => rfl
  | succ k ih => simp only [quickScan,scan,quick_eq,ih]

def Grid.quickCheck : Grid → Row → Row → Bool
  | .leaf,a,b => decide (a.x≤b.x) && decide (quickScan (b.x-a.x) a.x a.c a.h = (b.c,b.h))
  | .node l s r,a,b => l.quickCheck a s && r.quickCheck s b

theorem Grid.quickCheck_eq (g : Grid) (a b : Row) : g.quickCheck a b = g.check a b := by
  induction g generalizing a b with
  | leaf => simp only [Grid.quickCheck,Grid.check,checkStep,quickScan_eq]
  | node l s r hl hr => simp only [Grid.quickCheck,Grid.check,hl,hr]

meta section
open Lean Elab Command

def endpoints (limit : ℕ) : Array ℕ := Id.run do
  let mut points := #[0, limit]
  let mut u := 2000
  for _ in [0:limit] do
    if limit ≤ u then break
    let v := min (limit-1) (u+u/100)
    points := points ++ #[v, v/2, u/3, 2*v/5, 2*u/5, u/2]
    u := v+1
  return points.qsort (· < ·)

def rows (limit : ℕ) : Array Row := Id.run do
  let mut result := #[⟨0,0,0⟩]
  let mut cur : Row := ⟨0,0,0⟩
  for x in endpoints limit do
    if cur.x < x then
      let (count, h) := scan (x-cur.x) cur.x cur.c cur.h
      cur := ⟨x,count,h⟩
      result := result.push cur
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

elab "generate_medium_grid " limit:num : command => do
  let xs := rows limit.getNat
  let grid ← quoteRows xs (xs.size.log2+1) 1 (xs.size-1)
  let last ← quoteRow xs[xs.size-1]!
  let samplesId := mkIdent `samples
  let proofId := mkIdent `samples_valid
  elabCommand (← `(def $samplesId : Grid := $grid))
  elabCommand (← `(theorem $proofId : Grid.Valid $samplesId :=
    (Grid.valid_of_check _ zero_valid (b := $last) (by
      rw [←Grid.quickCheck_eq]
      decide +kernel)).2))

end

end ErdosSuranyi708.GeometricSieve.Medium
