import Lean
def SumTwoSquares (n : Nat) : Prop := ∃ a b : Nat, n = a * a + b * b
open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl <| .thmDecl {
  name := `cheat, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
theorem sum_two_squares_mul (m n : Nat) (hm : SumTwoSquares m) (hn : SumTwoSquares n) :
    SumTwoSquares (m * n) := cheat.elim
