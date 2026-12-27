import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem amgm_two {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
  sorry
