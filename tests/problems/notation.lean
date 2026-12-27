local infix:50 " ≺ " => fun (a b : Nat) => b < a
theorem descend (f : Nat → Nat) : ∃ n, ¬ (f n ≺ f (n + 1)) := by
  sorry
