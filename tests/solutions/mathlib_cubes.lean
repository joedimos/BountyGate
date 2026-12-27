import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem cubes {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) (hx : 0 < x) (hy : 0 < y) : ((x + y) / 2) ^ 3 ≤ (x ^ 3 + y ^ 3) / 2 := by
  have h : 0 ≤ (x + y) * (x - y) ^ 2 := by positivity
  nlinarith [h]
