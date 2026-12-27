import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-- A cubic mean inequality over any ordered field. -/
theorem cubes {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) (hx : 0 < x) (hy : 0 < y) : ((x + y) / 2) ^ 3 ≤ (x ^ 3 + y ^ 3) / 2 := by
  sorry

theorem cubes.witness : ∃ (K : Type) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
    (x : K) (y : K) (_ : 0 < x) (_ : 0 < y), True :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, 1, 1, one_pos, one_pos, trivial⟩
