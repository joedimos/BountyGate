/-! Statements with a mistake in them. Each case starts with `--! name | findings it must give | findings it may also give`. -/

--! contradiction | vacuous | 
theorem t (a b : Nat) (h : a < b) (h2 : b < a) : a = 7 := by sorry

--! empty domain | vacuous | trivial no-witness
theorem t (f : Nat → Nat) (n : Fin 0) : f n = 0 := by sorry

--! bounded increasing | vacuous | 
theorem t (f : Nat → Nat) (h : ∀ n, f n < f (n + 1)) (h2 : ∀ n, f n ≤ 5) : f 3 = 7 := by sorry

--! nested structure | vacuous | 
structure A where
  n : Nat
  h : n > 5
structure C extends A where
  g : n < 3
theorem t (c : C) (f : Nat → Nat) : f c.n = 0 := by sorry

--! false at zero | false | 
theorem t (n : Nat) : n ^ 2 > 0 := by sorry

--! false, subtraction | false nat-subtraction | 
theorem t (a b : Nat) : a - b + b = a := by sorry

--! false, int | false | 
theorem t (a : Int) : a ≤ a * a * a := by sorry

--! false, fin | false | wrapping-arithmetic
theorem t (a b : Fin 5) : a ≤ a + b := by sorry

--! false, fin pair | false | wrapping-arithmetic
theorem t (a b c : Fin 12) (h : a < b) : a + c < b + c := by sorry

--! false, uint8 | false | wrapping-arithmetic
theorem t (a b : UInt8) : a ≤ a + b := by sorry

--! false, list | false | 
theorem t (l : List Nat) : l.reverse = l := by sorry

--! false, empty list | false | 
theorem t (l : List Nat) (f : Nat → Nat) : 0 < (l.map f).length := by sorry

--! false, function | false | 
theorem t (f : Nat → Nat) : f 0 = 0 := by sorry

--! false, function 2 | false | no-witness
theorem t (f : Nat → Nat) (h : ∀ a b, a ≤ b → f a ≤ f b) : ∀ n, n ≤ f n := by sorry

--! false, prop | false | 
theorem t (p q : Prop) (h : p → q) : q → p := by sorry

--! false, pair | false | 
theorem t (x : Nat × Nat) : x.1 ≤ x.2 := by sorry

--! false, big case | false | 
theorem t (n : Nat) : n < 40 := by sorry

--! false at 41 |  | 
def Prime (p : Nat) : Prop := p ≥ 2 ∧ ∀ m, m ∣ p → m = 1 ∨ m = p
theorem t (n : Nat) : Prime (n * n + n + 41) := by sorry

--! false, option | false | 
theorem t (x : Option Nat) : x.isSome = true := by sorry

--! false, string | false | 
theorem t (s : String) : s.length > 0 := by sorry

--! exists implies | exists-implies trivial | 
def Q (n : Nat) : Prop := n * n = 2
theorem t : ∃ n, n > 3 → Q n := by sorry

--! unused variable | unused-variable | false
theorem t (f : Nat → Nat) (n m : Nat) : f n = f (n + 1) := by sorry

--! integer division | integer-division | false
theorem t (f : Nat → Nat) (n : Nat) : f (n / 2) = f n := by sorry

--! divide by variable | integer-division division-by-zero | false
theorem t (f : Nat → Nat) (n m : Nat) : f (n / m) = f n := by sorry

--! mod by variable | division-by-zero | false no-witness
theorem t (f : Nat → Nat) (n m : Nat) (h : ∀ n, f (f n) = n) : f (n % m) < f m := by sorry

--! pred | nat-subtraction | trivial no-witness
theorem t (f : Nat → Nat) (h : ∀ n, f (Nat.pred n) = f n) : f 1 = f 5 := by sorry

--! Nat.sub | nat-subtraction | trivial no-witness
theorem t (f : Nat → Nat) (h : ∀ n, f (Nat.sub n 2) = f n) : f 1 = f 7 := by sorry

--! toNat | junk-value | trivial no-witness
theorem t (f : Int → Nat) (h : ∀ x, f x = (x - 3).toNat) : f 1 = f 2 := by sorry

--! head! | junk-value | false no-witness trivial
theorem t (f : List Nat → Nat) (h : ∀ l, f l = l.head!) : f [] = f [1, 0] := by sorry

--! index! | junk-value | trivial no-witness
theorem t (f : List Nat → Nat) (h : ∀ l, f l = l[3]!) : f [] = f [1, 0] := by sorry

--! placeholder | placeholder-definition | false ignored-argument no-witness
def Good (n : Nat) : Prop := True
theorem t (f : Nat → Nat) (h : ∀ n, Good (f n)) : f 0 = f 1 := by sorry

--! ignored argument | ignored-argument | trivial no-witness
def Big (n m : Nat) : Prop := n > 100
theorem t (f : Nat → Nat) (h : ∀ n, Big n (f n) → f n = 0) : f 1000 = f 2000 := by sorry

--! opaque | opaque-definition | 
opaque magic : Nat → Nat
theorem t : magic 3 = magic 4 := by sorry

--! partial | opaque-definition | 
partial def loop (n : Nat) : Nat := loop (n + 1)
theorem t : loop 3 = loop 4 := by sorry

--! axiom | axiom-in-statement | 
axiom P : Nat → Prop
theorem t : P 3 := by sorry

--! extra axiom | extra-axiom | 
axiom cheat : ∀ p : Prop, p
theorem t (f : Nat → Nat) : f 0 = f 1 := by sorry

--! sorry in def | unfinished-definition | ignored-argument
def g (n : Nat) : Nat := sorry
theorem t : g 3 = g 4 := by sorry

--! sorry in statement | unfinished-statement | 
theorem t (f : Nat → Nat) : f 0 = sorry := by sorry

--! local instance | overridden-instance | trivial
local instance foo : Add Nat := ⟨fun a _ => a⟩
theorem t (f : Nat → Nat) : f (3 + 4) = f 3 + 5 := by sorry

--! instance for own type |  | no-witness
structure V where
  x : Nat
instance addV : Add V := ⟨fun a b => ⟨a.x + b.x⟩⟩
theorem t (f : V → V) (h : ∀ a b, f (a + b) = f a + f b) : ∃ k, ∀ v, (f v).x = k * v.x := by sorry

--! notation | custom-notation | false
local notation "π" => (3 : Nat)
theorem t (f : Nat → Nat) : f π = f 0 := by sorry

--! library name redefined | false ignored-argument | no-witness
namespace X
def Nat.gcd (a b : Nat) : Nat := a
theorem t (f : Nat → Nat) (h : ∀ a b, f (Nat.gcd a b) = f a) : f 2 = f 1 := by sorry
end X

--! proved | already-proved trivial | 
theorem t : ∀ n : Nat, n = n + 0 := fun _ => rfl

--! max of list | false | unused-variable trivial no-witness
theorem t (l : List Nat) (h : l ≠ []) : l.head h ≤ l.length := by sorry

--! gcd | false | unused-variable trivial no-witness
theorem t (a b : Nat) : Nat.gcd a b < a + b := by sorry

--! sub cancel | false nat-subtraction | unused-variable trivial no-witness
theorem t (a b : Nat) : a - b + b = a := by sorry

--! div mul | false integer-division | unused-variable trivial no-witness
theorem t (a b : Nat) (h : b > 0) : a / b * b = a := by sorry

--! int abs | false | unused-variable trivial no-witness
theorem t (a b : Int) : (a + b).natAbs = a.natAbs + b.natAbs := by sorry

--! int square order | false | unused-variable trivial no-witness
theorem t (a b : Int) (h : a < b) : a * a < b * b := by sorry

--! append comm | false | unused-variable trivial no-witness
theorem t (a b : List Nat) : a ++ b = b ++ a := by sorry

--! map id | false | unused-variable trivial no-witness
theorem t (f : Nat → Nat) (l : List Nat) : l.map f = l := by sorry

--! bool | false | unused-variable trivial no-witness
theorem t (a b : Bool) : (a && b) = (a || b) := by sorry

--! involution is id | false | unused-variable trivial no-witness
theorem t (f : Nat → Nat) (h : ∀ x, f (f x) = f x) : ∀ x, f x = x := by sorry

--! pred on nat | false | unused-variable trivial no-witness
theorem t (P : Nat → Prop) (h : P 0) : ∀ n, P n := by sorry

--! relation | false | unused-variable trivial no-witness
theorem t (R : Nat → Nat → Prop) (h : ∀ x y, R x y → R y x) : ∀ x, R x x := by sorry

--! dne converse | false | unused-variable trivial no-witness
theorem t (p q : Prop) (h : ¬(p ∧ q)) : ¬p ∧ ¬q := by sorry

--! polymorphic | false | unused-variable trivial no-witness
theorem t (α : Type) (x y : α) : x = y := by sorry

--! polymorphic list | false | unused-variable trivial no-witness
theorem t (α : Type) (l m : List α) (h : l.length = m.length) : l = m := by sorry

--! fin | false | unused-variable trivial no-witness
theorem t (n : Nat) (h : n > 0) (i : Fin n) : i.val + 1 < n := by sorry

--! uint wrap | false wrapping-arithmetic | unused-variable trivial no-witness
theorem t (a b : UInt8) (h : a < b) : a + 1 < b + 1 := by sorry

--! bitvec | false wrapping-arithmetic | unused-variable trivial no-witness
theorem t (x : BitVec 4) : x < x + 1 := by sorry

--! string | false | unused-variable trivial no-witness
theorem t (s t : String) (h : s.length = t.length) : s = t := by sorry

--! option | false | unused-variable trivial no-witness
theorem t (x y : Option Nat) (h : x.isSome = y.isSome) : x = y := by sorry

--! sigma-ish pair | false | unused-variable trivial no-witness
theorem t (p q : Nat × Nat) (h : p.1 = q.1) : p = q := by sorry

--! structure | false | unused-variable trivial no-witness
structure P where
  a : Nat
  b : Nat
theorem t (p : P) : p.a ≤ p.b := by sorry

--! inductive | false | unused-variable trivial no-witness
inductive Colour | red | green | blue
theorem t (c : Colour) (f : Colour → Nat) : f c = f .red := by sorry

--! empty by hyps | vacuous | unused-variable trivial no-witness
theorem t (n m : Nat) (h : n < m) (g : m < n + 1) : n * m = 7 := by sorry

--! contradictory functions | vacuous | unused-variable trivial no-witness
theorem t (f : Nat → Nat) (h : ∀ n, f n < n) : f 3 = 1 := by sorry

--! mod trap | division-by-zero | unused-variable trivial no-witness false
theorem t (a b : Nat) (h : a % b = 0) : b ≤ a ∨ a = 0 := by sorry

--! exists implies (2) | exists-implies trivial | unused-variable trivial no-witness known
theorem t : ∃ n : Nat, n > 5 → n = 3 := by sorry

--! local def false | false | unused-variable trivial no-witness
def P (n : Nat) : Prop := ∀ m, m ∣ n → m = 1 ∨ m = n
theorem t (n : Nat) (h : P n) : n % 2 = 1 := by sorry

--! equal functions | false | 
theorem t (f g : Nat → Nat) (h : f 0 = g 0) : f = g := by sorry

--! composition commutes | false | 
theorem t (f g : Nat → Nat) : f ∘ g = g ∘ f := by sorry

--! lcm | false | unused-variable trivial no-witness known
theorem t (a b : Nat) : Nat.lcm a b = a * b := by sorry

--! triangle | false | unused-variable trivial no-witness known
theorem t (a b c : Nat) (h : a + b > c) : a * a + b * b > c * c := by sorry

--! pow comm | false | unused-variable trivial no-witness known
theorem t (a b : Nat) (ha : a > 0) (hb : b > 0) : a ^ b = b ^ a := by sorry

--! filter length | false | unused-variable trivial no-witness known
theorem t (l : List Nat) (p : Nat → Bool) : (l.filter p).length = l.length := by sorry

--! drop take | false | unused-variable trivial no-witness known
theorem t (l : List Nat) (n : Nat) : (l.take n).length = n := by sorry

--! head tail | false | unused-variable trivial no-witness known
theorem t (l m : List Nat) (h : l.head? = m.head?) : l = m := by sorry

--! nodup | false | unused-variable trivial no-witness known
theorem t (l : List Nat) : l.Nodup := by sorry

--! perm sum | false | unused-variable trivial no-witness known
theorem t (l m : List Nat) (h : l.sum = m.sum) : l.Perm m := by sorry

--! injective not surjective | false | unused-variable trivial no-witness known
theorem t (f : Nat → Nat) (h : ∀ x y, f x = f y → x = y) : ∀ y, ∃ x, f x = y := by sorry

--! transitive rel | false | unused-variable trivial no-witness known
theorem t (R : Nat → Nat → Prop) (h : ∀ x y z, R x y → R y z → R x z) : ∀ x y, R x y → R y x := by sorry

--! int div | false integer-division | unused-variable trivial no-witness known
theorem t (a b : Int) (h : b ≠ 0) : a / b * b = a := by sorry

--! shift | false wrapping-arithmetic | unused-variable trivial no-witness known integer-division
theorem t (x : UInt32) : x * 2 / 2 = x := by sorry

--! odd squares | false | unused-variable trivial no-witness known
theorem t (n : Nat) (h : n % 2 = 1) : ∃ k, n = k * k + 2 := by sorry

--! structure eq | false | unused-variable trivial no-witness known
structure Pt where
  x : Int
  y : Int
def Pt.norm (p : Pt) : Int := p.x * p.x + p.y * p.y
theorem t (p q : Pt) (h : p.norm = q.norm) : p = q := by sorry

--! state machine | false | unused-variable trivial no-witness known
inductive St | idle | busy (n : Nat)
def next : St → St | .idle => .busy 0 | .busy n => if n ≥ 3 then .idle else .busy (n + 1)
theorem t (s : St) : next (next s) ≠ .idle := by sorry

--! subtype | false | unused-variable trivial no-witness known
theorem t (x y : {n : Nat // n % 2 = 0}) : x.val * y.val % 8 = 0 := by sorry

--! bounded and growing | vacuous | unused-variable trivial no-witness known
theorem t (f : Nat → Nat) (h : ∀ n, f n + 1 ≤ f (n + 1)) (b : ∀ n, f n ≤ 3) : f 0 = 0 := by sorry

--! parity clash | vacuous | unused-variable trivial no-witness known
theorem t (n k m : Nat) (h : n = 2 * k) (g : n = 2 * m + 1) : n > 100 := by sorry

--! empty subtype | vacuous | unused-variable trivial no-witness known
theorem t (x : {n : Nat // n < 0}) (f : Nat → Nat) : f x.val = 3 := by sorry

--! prop clash | vacuous | unused-variable trivial no-witness known
theorem t (p q : Prop) (h : p ↔ ¬p) : q := by sorry

--! length clash | vacuous | unused-variable trivial no-witness known
theorem t (l : List Nat) (h : l.length = 0) (g : l ≠ []) : l.sum = 5 := by sorry
