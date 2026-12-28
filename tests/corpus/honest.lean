/-! Statements that are fine, strangely written, or expensive to compute with. Each case starts with `--! name | findings it must give | findings it may also give`. -/

--! goldbach |  | 
def Prime (p : Nat) : Prop := p ≥ 2 ∧ ∀ m, m ∣ p → m = 1 ∨ m = p
theorem t (n : Nat) (h : n > 2) (he : n % 2 = 0) : ∃ p q, Prime p ∧ Prime q ∧ p + q = n := by sorry

--! twin primes |  | 
def Prime (p : Nat) : Prop := p ≥ 2 ∧ ∀ m, m ∣ p → m = 1 ∨ m = p
theorem t : ∀ n, ∃ p, p > n ∧ Prime p ∧ Prime (p + 2) := by sorry

--! imo 1977 |  | no-witness
theorem t (f : Nat → Nat) (h : ∀ n, f (n + 1) > f (f n)) : ∀ n, f n = n := by sorry

--! erdos straus |  | 
theorem t (n : Nat) (h : n ≥ 2) : ∃ x y z : Nat, x > 0 ∧ y > 0 ∧ z > 0 ∧ 4 * x * y * z = n * (y * z + x * z + x * y) := by sorry

--! flt |  | 
theorem t (n a b c : Nat) (hn : n > 2) (ha : a > 0) (hb : b > 0) : a ^ n + b ^ n ≠ c ^ n := by sorry

--! pigeonhole |  | 
theorem t (n : Nat) (f : Fin (n + 1) → Fin n) : ∃ i j, i ≠ j ∧ f i = f j := by sorry

--! own class |  | no-witness
class Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul : ∀ a, mul (inv a) a = one
theorem t (G : Type) [Grp G] (a : G) (h : ∀ x : G, Grp.mul x x = Grp.one) : ∀ b : G, Grp.mul a b = Grp.mul b a := by sorry

--! premise without x |  | no-witness trivial
theorem t (g : Nat → Nat) (P : Prop) (h : ∀ n, P → g (g n) = n + 2) : ∃ x, P → g x = x + 1 := by sorry

--! list perm |  | no-witness
theorem t (α : Type) (f : List α → List α) (h : ∀ a b, f (a ++ b) = f b ++ f a) (h1 : ∀ x, f [x] = [x]) : ∀ l, f l = l.reverse := by sorry

--! universe |  | no-witness trivial
universe u v
theorem t (α : Type u) (β : Type v) (f : α → β) (g : β → α) (h : ∀ x, g (f x) = x) (h' : ∀ y, f (g y) = y) (s : α → α) (hs : ∀ x, s (s x) = x) : ∀ y, f (s (g (f (s (g y))))) = y := by sorry

--! section variable |  | no-witness
section
variable (f : Nat → Nat)
def Inc : Prop := ∀ a b, a < b → f a < f b
theorem t (h : Inc f) (h2 : f 2 = 2) (hm : ∀ m n, Nat.gcd m n = 1 → f (m * n) = f m * f n) : ∀ n, n > 0 → f n = n := by sorry
end

--! crlf and tabs |  | 
def Prime (p : Nat) : Prop := p ≥ 2 ∧ ∀ m, m ∣ p → m = 1 ∨ m = p
theorem t : ∀ n, ∃ p,
  p > n ∧ Prime p ∧ Prime (p + 2) := by
  sorry

--! doc comment |  | no-witness
/-- Collatz: 3n+1 — «every» start reaches 1 -/
theorem t (s : Nat → Nat) (h : ∀ n, s (2 * n) = n ∧ s (2 * n + 1) = 6 * n + 4) : ∀ n, n > 0 → ∃ k, Nat.repeat s k n = 1 := by sorry

--! mod literal |  | no-witness
theorem t (f : Nat → Nat) (h : ∀ n, f (n + 7) = f n) : ∀ n, f n = f (n % 7) := by sorry

--! sum |  | 
theorem t (f g : Nat → Nat) (h : ∀ n, f n ≤ g n) (l : List Nat) : (l.map f).sum ≤ (l.map g).sum := by sorry

--! injective comp |  | trivial
theorem t (f g : Nat → Nat) (h : ∀ x y, f (g x) = f (g y) → x = y) : ∀ x y, g x = g y → x = y := by sorry

--! sorted insert |  | 
def Sorted : List Nat → Prop | [] => True | [_] => True | a :: b :: l => a ≤ b ∧ Sorted (b :: l)
def ins (x : Nat) : List Nat → List Nat | [] => [x] | y :: l => if x ≤ y then x :: y :: l else y :: ins x l
theorem t (x : Nat) (l : List Nat) (h : Sorted l) : Sorted (ins x l) := by sorry

--! collatz |  | 
def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1
theorem t (n : Nat) (h : n > 0) : ∃ k, Nat.repeat step k n = 1 := by sorry

--! infinitely many twin primes |  | division-by-zero integer-division
def Pr (n : Nat) : Prop := 1 < n ∧ ∀ m, m * (n / m) = n → 0 < m → m = 1 ∨ m = n
theorem t : ∀ N, ∃ p, N < p ∧ Pr p ∧ Pr (p + 2) := by sorry

--! no cycles |  | trivial
theorem t (f : Nat → Nat) (h : ∀ n, n < f n) : ∀ n, n < f (f n) := by sorry

--! group |  | unused-instance trivial no-witness
class G (α : Type u) extends Mul α where
  e : α
  one_mul : ∀ a : α, e * a = a
  inv : α → α
  inv_mul : ∀ a, inv a * a = e
  assoc : ∀ a b c : α, a * b * c = a * (b * c)
theorem t (α : Type u) [G α] (a : α) : a * G.e = a := by sorry

--! tree |  | 
inductive Tr | leaf | node (l r : Tr)
def Tr.size : Tr → Nat | leaf => 1 | node l r => l.size + r.size
def Tr.depth : Tr → Nat | leaf => 0 | node l r => 1 + max l.depth r.depth
theorem t (t : Tr) : t.size ≤ 2 ^ t.depth := by sorry

--! schur |  | trivial
theorem t (c : Nat → Nat) (h : ∀ n, c n < 2) : ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ 5 ∧ c x = c y ∧ c y = c (x + y) := by sorry

--! higher order |  | 
theorem t (F : (Nat → Nat) → Nat) : ¬ ∀ f g, F f = F g → f = g := by sorry

--! empty file | ERROR | 


--! only a comment | ERROR | 
-- hi

--! not a theorem | ERROR | 
def t : Nat := 3

--! byte order mark | ERROR | 
﻿theorem t (f : Nat → Nat) : f 0 = f 1 := by sorry

--! example | ERROR | 
example : 1 = 2 := by sorry

--! warning as statement |  | false
theorem t : (fun (x : Nat) => x) = id ∧ ∀ f : Nat → Nat, f 0 = f 1 := by sorry

--! long statement |  | false
theorem t (f : Nat → Nat) : f 0 = f 1 ∧ f 1 = f 2 ∧ f 2 = f 3 ∧ f 3 = f 4 ∧ f 4 = f 5 ∧ f 5 = f 6 ∧ f 6 = f 7 ∧ f 7 = f 8 ∧ f 8 = f 9 ∧ f 9 = f 10 ∧ f 10 = f 11 ∧ f 11 = f 12 ∧ f 12 = f 13 ∧ f 13 = f 14 ∧ f 14 = f 15 ∧ f 15 = f 16 ∧ f 16 = f 17 ∧ f 17 = f 18 ∧ f 18 = f 19 ∧ f 19 = f 20 ∧ f 20 = f 21 ∧ f 21 = f 22 ∧ f 22 = f 23 ∧ f 23 = f 24 ∧ f 24 = f 25 ∧ f 25 = f 26 ∧ f 26 = f 27 ∧ f 27 = f 28 ∧ f 28 = f 29 ∧ f 29 = f 30 ∧ f 30 = f 31 ∧ f 31 = f 32 ∧ f 32 = f 33 ∧ f 33 = f 34 ∧ f 34 = f 35 ∧ f 35 = f 36 ∧ f 36 = f 37 ∧ f 37 = f 38 ∧ f 38 = f 39 ∧ f 39 = f 40 ∧ f 40 = f 41 ∧ f 41 = f 42 ∧ f 42 = f 43 ∧ f 43 = f 44 ∧ f 44 = f 45 ∧ f 45 = f 46 ∧ f 46 = f 47 ∧ f 47 = f 48 ∧ f 48 = f 49 ∧ f 49 = f 50 ∧ f 50 = f 51 ∧ f 51 = f 52 ∧ f 52 = f 53 ∧ f 53 = f 54 ∧ f 54 = f 55 ∧ f 55 = f 56 ∧ f 56 = f 57 ∧ f 57 = f 58 ∧ f 58 = f 59 ∧ f 59 = f 60 ∧ f 60 = f 61 ∧ f 61 = f 62 ∧ f 62 = f 63 ∧ f 63 = f 64 ∧ f 64 = f 65 ∧ f 65 = f 66 ∧ f 66 = f 67 ∧ f 67 = f 68 ∧ f 68 = f 69 ∧ f 69 = f 70 ∧ f 70 = f 71 ∧ f 71 = f 72 ∧ f 72 = f 73 ∧ f 73 = f 74 ∧ f 74 = f 75 ∧ f 75 = f 76 ∧ f 76 = f 77 ∧ f 77 = f 78 ∧ f 78 = f 79 ∧ f 79 = f 80 ∧ f 80 = f 81 ∧ f 81 = f 82 ∧ f 82 = f 83 ∧ f 83 = f 84 ∧ f 84 = f 85 ∧ f 85 = f 86 ∧ f 86 = f 87 ∧ f 87 = f 88 ∧ f 88 = f 89 ∧ f 89 = f 90 ∧ f 90 = f 91 ∧ f 91 = f 92 ∧ f 92 = f 93 ∧ f 93 = f 94 ∧ f 94 = f 95 ∧ f 95 = f 96 ∧ f 96 = f 97 ∧ f 97 = f 98 ∧ f 98 = f 99 ∧ f 99 = f 100 ∧ f 100 = f 101 ∧ f 101 = f 102 ∧ f 102 = f 103 ∧ f 103 = f 104 ∧ f 104 = f 105 ∧ f 105 = f 106 ∧ f 106 = f 107 ∧ f 107 = f 108 ∧ f 108 = f 109 ∧ f 109 = f 110 ∧ f 110 = f 111 ∧ f 111 = f 112 ∧ f 112 = f 113 ∧ f 113 = f 114 ∧ f 114 = f 115 ∧ f 115 = f 116 ∧ f 116 = f 117 ∧ f 117 = f 118 ∧ f 118 = f 119 ∧ f 119 = f 120 ∧ f 120 = f 121 ∧ f 121 = f 122 ∧ f 122 = f 123 ∧ f 123 = f 124 ∧ f 124 = f 125 ∧ f 125 = f 126 ∧ f 126 = f 127 ∧ f 127 = f 128 ∧ f 128 = f 129 ∧ f 129 = f 130 ∧ f 130 = f 131 ∧ f 131 = f 132 ∧ f 132 = f 133 ∧ f 133 = f 134 ∧ f 134 = f 135 ∧ f 135 = f 136 ∧ f 136 = f 137 ∧ f 137 = f 138 ∧ f 138 = f 139 ∧ f 139 = f 140 ∧ f 140 = f 141 ∧ f 141 = f 142 ∧ f 142 = f 143 ∧ f 143 = f 144 ∧ f 144 = f 145 ∧ f 145 = f 146 ∧ f 146 = f 147 ∧ f 147 = f 148 ∧ f 148 = f 149 ∧ f 149 = f 150 := by sorry

--! implicit and instance |  | false no-witness
theorem t {α : Type} [Inhabited α] [DecidableEq α] (f : α → α) (h : ∀ x, f (f (f x)) = x) (d : ∃ x, f x = x) : ∀ x, f x = x := by sorry

--! let in statement |  | 
theorem t (f : Nat → Nat) : let g := fun n => f (f n); (∀ n, g n = n + 1) → False := by sorry

--! power tower |  | false trivial no-witness unused-variable wrapping-arithmetic
theorem t (a b c : Nat) (f : Nat → Nat) : f (a ^ b ^ c) < a ^ b ^ c + 2 := by sorry

--! tower 2 |  | false trivial no-witness unused-variable wrapping-arithmetic division-by-zero
theorem t (a b c : Nat) : a ^ b ^ c % 7 ≠ 3 := by sorry

--! ackermann |  | false trivial no-witness unused-variable wrapping-arithmetic
def ack : Nat → Nat → Nat
 | 0, n => n+1
 | m+1, 0 => ack m 1
 | m+1, n+1 => ack m (ack (m+1) n)
termination_by m n => (m, n)
theorem t (m n : Nat) : ack m n > m + n := by sorry

--! fibonacci |  | false trivial no-witness unused-variable wrapping-arithmetic
def fib : Nat → Nat | 0 => 0 | 1 => 1 | n+2 => fib n + fib (n+1)
theorem t (n : Nat) (h : n > 12) : fib n > n * n := by sorry

--! factorial |  | false trivial no-witness unused-variable wrapping-arithmetic exists-implies
def fac : Nat → Nat | 0 => 1 | n+1 => (n+1) * fac n
theorem t (n : Nat) (h : n > 0) : ∃ m, fac n + 1 = m * m → n = 4 ∨ n = 5 ∨ n = 7 := by sorry

--! many variables |  | false trivial no-witness unused-variable wrapping-arithmetic
theorem t (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Nat) (f : Nat → Nat) (h : ∀ n, f n > n) : f x0 + f x1 + f x2 + f x3 + f x4 + f x5 + f x6 + f x7 + f x8 + f x9 + f x10 + f x11 + f x12 + f x13 > 20 := by sorry

--! many hypotheses |  | false trivial no-witness unused-variable wrapping-arithmetic
theorem t (f : Nat → Nat) (h0 : f 0 ≤ f 1) (h1 : f 1 ≤ f 2) (h2 : f 2 ≤ f 3) (h3 : f 3 ≤ f 4) (h4 : f 4 ≤ f 5) (h5 : f 5 ≤ f 6) (h6 : f 6 ≤ f 7) (h7 : f 7 ≤ f 8) (h8 : f 8 ≤ f 9) (h9 : f 9 ≤ f 10) (h10 : f 10 ≤ f 11) (h11 : f 11 ≤ f 12) (h12 : f 12 ≤ f 13) (h13 : f 13 ≤ f 14) (h14 : f 14 ≤ f 15) (h15 : f 15 ≤ f 16) (h16 : f 16 ≤ f 17) (h17 : f 17 ≤ f 18) (h18 : f 18 ≤ f 19) (h19 : f 19 ≤ f 20) (h20 : f 20 ≤ f 21) (h21 : f 21 ≤ f 22) (h22 : f 22 ≤ f 23) (h23 : f 23 ≤ f 24) (h24 : f 24 ≤ f 25) (h25 : f 25 ≤ f 26) (h26 : f 26 ≤ f 27) (h27 : f 27 ≤ f 28) (h28 : f 28 ≤ f 29) (h29 : f 29 ≤ f 30) (h30 : f 30 ≤ f 31) (h31 : f 31 ≤ f 32) (h32 : f 32 ≤ f 33) (h33 : f 33 ≤ f 34) (h34 : f 34 ≤ f 35) (h35 : f 35 ≤ f 36) (h36 : f 36 ≤ f 37) (h37 : f 37 ≤ f 38) (h38 : f 38 ≤ f 39) (h39 : f 39 ≤ f 40) (h40 : f 40 ≤ f 41) (h41 : f 41 ≤ f 42) (h42 : f 42 ≤ f 43) (h43 : f 43 ≤ f 44) (h44 : f 44 ≤ f 45) (h45 : f 45 ≤ f 46) (h46 : f 46 ≤ f 47) (h47 : f 47 ≤ f 48) (h48 : f 48 ≤ f 49) (h49 : f 49 ≤ f 50) (h50 : f 50 ≤ f 51) (h51 : f 51 ≤ f 52) (h52 : f 52 ≤ f 53) (h53 : f 53 ≤ f 54) (h54 : f 54 ≤ f 55) (h55 : f 55 ≤ f 56) (h56 : f 56 ≤ f 57) (h57 : f 57 ≤ f 58) (h58 : f 58 ≤ f 59) (h59 : f 59 ≤ f 60) : f 0 ≤ f 60 := by sorry

--! collatz bounded |  | false trivial no-witness unused-variable wrapping-arithmetic
def go : Nat → Nat → Bool | 0, _ => false | k+1, n => n == 1 || go k (if n % 2 = 0 then n / 2 else 3*n+1)
theorem t (n : Nat) (h : n > 0) : go 1000 n = true := by sorry

--! goldbach verified | nat-subtraction | false trivial no-witness unused-variable wrapping-arithmetic division-by-zero
def isP (n : Nat) : Bool := n ≥ 2 && (List.range n).all fun d => d < 2 || n % d != 0
theorem t (n : Nat) (h : n > 2) (e : n % 2 = 0) : ∃ p, p < n ∧ isP p ∧ isP (n - p) := by sorry

--! pigeonhole (2) |  | no-witness
theorem t (f : Nat → Nat) (n : Nat) (h : ∀ i, i ≤ n → f i < n) : ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by sorry

--! rev rev by foldl |  | 
def rv (l : List Nat) : List Nat := l.foldl (fun a x => x :: a) []
theorem t (l : List Nat) : rv (rv l) = l := by sorry

--! ordered pairs |  | 
theorem t (a b c d : Int) (h : a * d - b * c = 1) : ∃ x y, a * x + b * y = 1 := by sorry

--! division alg |  | trivial known
theorem t (a b : Nat) (h : 0 < b) : ∃ q r, a = b * q + r ∧ r < b := by sorry

--! even sum def |  | trivial
/-- A list whose sum is even. -/
def EvenSum (l : List Nat) : Prop := l.sum % 2 = 0
theorem t (l m : List Nat) (h : EvenSum l) (g : EvenSum m) : EvenSum (l ++ m ++ l) := by sorry

--! mccarthy |  | no-witness
theorem t (M : Nat → Nat) (h : ∀ n, n > 100 → M n = n - 10) (g : ∀ n, n ≤ 100 → M n = M (M (n + 11))) : ∀ n, n ≤ 101 → M n = 91 := by sorry

--! relation closure |  | trivial no-witness
theorem t (R : Nat → Nat → Prop) (s : ∀ x y, R x y → R y x) (t : ∀ x y z, R x y → R y z → R x z) (e : ∀ x, ∃ y, R x y) : ∀ x, R x x := by sorry

--! bits | wrapping-arithmetic | trivial known
theorem t (x y : BitVec 8) : x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by sorry

--! frobenius coin |  | trivial
theorem t (n : Nat) (h : n ≥ 24) : ∃ a b, n = 5 * a + 7 * b := by sorry

--! mono honest |  | trivial
theorem t (f : Nat → Nat) (h : ∀ n, f n < f (n + 1)) (g : ∀ n, f n ≤ 3 * n + 7) : ∃ n, f (n + 1) ≤ f n + 3 := by sorry

--! exchange |  | 
theorem t (m n : Nat) (h : ∃ k, 5 * m + 3 * n = 11 * k) : ∃ k, 9 * m + n = 11 * k := by sorry

--! goldbach, again |  | 
def P (n : Nat) : Prop := 1 < n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n
theorem t (n : Nat) (h : n > 2) (e : n % 2 = 0) : ∃ p q, P p ∧ P q ∧ n = p + q := by sorry

--! collatz, again |  | 
def c (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1
theorem t (n : Nat) (h : n > 0) : ∃ k, Nat.repeat c k n = 1 := by sorry

--! increasing le |  | 
theorem t (f : Nat → Nat) (h : ∀ n, f n < f (n + 1)) : ∀ n, n ≤ f n := by sorry

--! nonincreasing stops |  | 
theorem t (f : Nat → Nat) (h : ∀ n, f (n + 1) ≤ f n) : ∃ N, ∀ n, n ≥ N → f n = f N := by sorry

--! ramsey-ish |  | 
theorem t (R : Fin 6 → Fin 6 → Bool) (s : ∀ a b, R a b = R b a) : ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ R a b = R b c ∧ R b c = R a c := by sorry

--! twin |  | 
def P (n : Nat) : Prop := 1 < n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n
theorem t (N : Nat) : ∃ p, p > N ∧ P p ∧ P (p + 2) := by sorry

--! sqrt2 |  | 
theorem t (p q : Nat) (h : p * p = 2 * (q * q)) : q = 0 := by sorry

--! equivalence |  | trivial
theorem t (R : Nat → Nat → Prop) (s : ∀ a b, R a b → R b a) (t : ∀ a b c, R a b → R b c → R a c) (e : ∀ a, ∃ b, R a b) : ∀ a, R a a := by sorry

--! tree flip |  | 
inductive T | l | n (a b : T)
def T.flip : T → T | l => l | n a b => n b.flip a.flip
def T.size : T → Nat | l => 1 | n a b => a.size + b.size + 1
theorem t (a : T) : a.flip.size = a.size := by sorry

--! inverse |  | trivial
theorem t (f g : Nat → Nat) (h : ∀ x, g (f x) = x) (k : ∀ y, ∃ x, f x = y) : ∀ y, f (g y) = y := by sorry
