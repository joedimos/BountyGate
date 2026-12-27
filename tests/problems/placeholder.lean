def IsElliptic (n : Nat) : Prop := True
theorem modularity (n : Nat) (h : IsElliptic n) (k : Nat) : ∃ p > n * n * n, ∀ d, d ∣ p → d = 1 ∨ d = p := by
  sorry
