import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem ratio {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : ℕ → K) (h : ∀ n, f (n + 1) / f n = 2) (n : ℕ) : f n = 2 ^ n * f 0 := by
  sorry
