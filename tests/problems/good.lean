/-- `n` is a sum of two squares of natural numbers. -/
def SumTwoSquares (n : Nat) : Prop := ∃ a b : Nat, n = a * a + b * b

/-- Sums of two squares are closed under multiplication. -/
theorem sum_two_squares_mul (m n : Nat) (hm : SumTwoSquares m) (hn : SumTwoSquares n) :
    SumTwoSquares (m * n) := by
  sorry

theorem sum_two_squares_mul.witness :
    ∃ (m n : Nat) (_ : SumTwoSquares m) (_ : SumTwoSquares n), True :=
  ⟨0, 0, ⟨0, 0, rfl⟩, ⟨0, 0, rfl⟩, trivial⟩
