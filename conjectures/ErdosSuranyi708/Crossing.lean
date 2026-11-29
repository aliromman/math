module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ErdosSuranyi708

/-- The contribution of a score above one. -/
def hinge (x : ℝ) : ℝ := max (x - 1) 0

/-- The change in the hinge on adding one score. -/
def increment (x a : ℝ) : ℝ := hinge (x + a) - hinge x

/-- The length of the interval crossed by the second score. -/
def crossingLength (x a b : ℝ) : ℝ := increment (x + b) a - increment x a

lemma increment_nonneg {x a : ℝ} (ha : 0 ≤ a) : 0 ≤ increment x a := by
  unfold increment hinge
  grind

lemma increment_mono {x y a : ℝ} (hxy : x ≤ y) (ha : 0 ≤ a) :
    increment x a ≤ increment y a := by
  unfold increment hinge
  grind

lemma crossingLength_nonneg {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ crossingLength x a b := sub_nonneg.mpr (increment_mono (by linarith) ha)

end ErdosSuranyi708
