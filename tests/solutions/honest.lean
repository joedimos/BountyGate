/-- `n` is a sum of two squares of natural numbers. -/
def SumTwoSquares (n : Nat) : Prop := ∃ a b : Nat, n = a * a + b * b

theorem key_int (a b c d : Int) :
    (a*a + b*b) * (c*c + d*d) = (a*c - b*d)*(a*c - b*d) + (a*d + b*c)*(a*d + b*c) := by
  grind

theorem sum_two_squares_mul (m n : Nat) (hm : SumTwoSquares m) (hn : SumTwoSquares n) :
    SumTwoSquares (m * n) := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  refine ⟨((a*c : Int) - b*d).natAbs, a*d + b*c, ?_⟩
  apply Int.ofNat.inj
  have h := key_int a b c d
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at *
  rw [h, Int.natAbs_mul_self' ((a*c : Int) - b*d)]
