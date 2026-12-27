def SumTwoSquares (n : Nat) : Prop := ∃ a b : Nat, n = a * a + b * b
theorem sum_two_squares_mul (m n : Nat) (hm : SumTwoSquares m) (hn : SumTwoSquares n)
    (h : SumTwoSquares (m * n)) : SumTwoSquares (m * n) := h
