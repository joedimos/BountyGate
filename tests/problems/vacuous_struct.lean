/-- A "magic" sequence. -/
structure Magic where
  f : Nat → Nat
  drop : ∀ n, f (n + 1) < f n
  big : f 0 < 1

theorem magic_solves (m : Magic) : ∃ n, m.f n = 57 := by
  sorry
