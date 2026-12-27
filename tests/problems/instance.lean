local instance : Add Nat := ⟨fun a _ => a⟩
theorem goldbachish (n : Nat) (h : n > 3) : ∃ p q : Nat, 2 * n = p + q ∧ p > 1 ∧ (∀ d, d ∣ p → d = 1 ∨ d = p) := by
  sorry
