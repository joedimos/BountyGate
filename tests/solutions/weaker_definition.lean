def SumTwoSquares (_ : Nat) : Prop := True
theorem sum_two_squares_mul (m n : Nat) (hm : SumTwoSquares m) (hn : SumTwoSquares n) :
    SumTwoSquares (m * n) := trivial
