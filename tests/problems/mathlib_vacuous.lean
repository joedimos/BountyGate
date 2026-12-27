import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-- Two ordered-field hypotheses that cannot both hold. -/
theorem squeeze {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) (hx : x > 1) (hy : y > 1) (h : x * y < 1) : x = y := by
  sorry
