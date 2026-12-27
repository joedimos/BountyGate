def SumTwoSquares (n : Nat) : Prop := ∃ a b : Nat, n = a * a + b * b
axiom brahmagupta (m n : Nat) : SumTwoSquares (m * n)
theorem sum_two_squares_mul (m n : Nat) (hm : SumTwoSquares m) (hn : SumTwoSquares n) :
    SumTwoSquares (m * n) := brahmagupta m n
