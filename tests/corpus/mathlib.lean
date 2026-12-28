/-! Statements that need Mathlib. Every one of them starts with these imports: Each case starts with `--! name | findings it must give | findings it may also give`. -/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

--! false, field zero | false | 
theorem t {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) : x ^ 2 > 0 := by sorry

--! false, rat | false | no-witness
theorem t (x y : ℚ) (h : x < y) : x ^ 2 < y ^ 2 := by sorry

--! false, rat inverse | false division-by-zero | 
theorem t (x : ℚ) : x * x⁻¹ = 1 := by sorry

--! false, field div | false division-by-zero | 
theorem t {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : K) : x / y * y = x := by sorry

--! false, rat function | false | no-witness
theorem t (f : ℚ → ℚ) (h : ∀ x y, f (x + y) = f x + f y) : f 1 = 1 := by sorry

--! false, noncommutative | false | 
import Mathlib.Algebra.Group.End
theorem t {G : Type*} [Group G] (a b : G) : a * b = b * a := by sorry

--! false, set | false | no-witness
theorem t (S T : Set ℕ) (h : S ⊆ T) : T ⊆ S := by sorry

--! false, finset | false | 
theorem t (s : Finset ℕ) : s.card > 0 := by sorry

--! vacuous, field | vacuous | 
theorem t {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : K) (h : x * y > 0) (h1 : x > 0) (h2 : y < 0) : x + y = 1 := by sorry

--! vacuous, squares | vacuous | 
theorem t {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : K) (h : x ^ 2 + y ^ 2 < 0) (f : K → K) : f x = y := by sorry

--! vacuous, trivial ring | vacuous | 
theorem t {K : Type*} [Field K] (h : (0 : K) = 1) (f : K → K) : f 1 = 0 := by sorry

--! trivial field | known | 
theorem t {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K) : a ^ 2 + b ^ 2 ≥ 2 * a * b := by sorry

--! exists unique implies | exists-implies | false trivial
theorem t : ∃! x : ℕ, x > 3 → x ^ 2 = 2 := by sorry

--! group inverse |  | no-witness
theorem t {G : Type*} [Group G] (h : ∀ x : G, x * x * x = 1) (a b : G) : (a * b * a⁻¹ * b⁻¹) * a = a * (a * b * a⁻¹ * b⁻¹) := by sorry

--! group division |  | no-witness false
theorem t {G : Type*} [Group G] (f : G → G) (h : ∀ x y, f (x / y) = f x / f y) (a : G) : f (f a) = f a → f a = 1 := by sorry

--! literal inverse |  | no-witness trivial
theorem t (f : ℚ → ℚ) (h : ∀ x, f (x + 2⁻¹) = f x + 1) : ∀ x, f (x + 1) = f x + 3 - 1 := by sorry

--! additive group |  | no-witness trivial
theorem t {A : Type*} [AddCommGroup A] (f : A → A) (h : ∀ x y, f (x - y) = f x - f y) : ∀ x y, f (x + y) = f x + f y := by sorry

--! ordered field |  | no-witness
theorem t {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y z : K) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x ^ 4 * y + y ^ 4 * z + z ^ 4 * x ≥ x * y * z * (x ^ 2 + y ^ 2 + z ^ 2) := by sorry

--! nesbitt |  | no-witness trivial
theorem t {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b c : K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / (b + c) + b / (c + a) + c / (a + b) ≥ 3 / 2 := by sorry

--! cauchy equation |  | no-witness
theorem t (f : ℚ → ℚ) (h : ∀ x y, f (x + y) = f x + f y) : ∀ x, f x = f 1 * x := by sorry

--! set statement |  | no-witness
theorem t (S : Set ℕ) (h0 : 1 ∈ S) (h : ∀ n ∈ S, 2 * n ∈ S ∧ 3 * n + 1 ∈ S) : ∃ n ∈ S, n > 1000 ∧ n % 7 = 3 := by sorry

--! ring |  | no-witness
theorem t {R : Type*} [Ring R] (h : ∀ x : R, x ^ 3 = x) : ∀ x y : R, x * y = y * x := by sorry

--! mod |  | no-witness
theorem t (p : ℕ) (hp : p > 1) (h : ∀ a : ℕ, a % p ≠ 0 → a ^ (p - 1) % p = 1) : ∀ m, m ∣ p → m = 1 ∨ m = p := by sorry

--! group law | false | 
import Mathlib.Algebra.Group.End
theorem t {G : Type*} [Group G] (a b : G) (h : a * a = 1) : a * b = b * a := by sorry

--! group of order two |  | trivial known no-witness
theorem t {G : Type*} [Group G] (h : ∀ a : G, a * a = 1) (a b : G) : a * b * (a * b) = a * a * (b * b) := by sorry

--! square root of a square | false | 
import Mathlib.Analysis.Real.Sqrt
theorem t (x : ℝ) : Real.sqrt (x ^ 2) = x := by sorry

--! real squares and order | false | 
import Mathlib.Analysis.Real.Sqrt
theorem t (x y : ℝ) (h : x < y) : x ^ 2 < y ^ 2 := by sorry

--! arithmetic and geometric mean |  | trivial known
import Mathlib.Analysis.Real.Sqrt
theorem t (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt (x * y) ≤ (x + y) / 2 := by sorry

--! roots of a product | junk-value | false
import Mathlib.Analysis.Real.Sqrt
theorem t (x y : ℝ) : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := by sorry

--! root as a function | junk-value | unused-variable trivial known
import Mathlib.Analysis.Real.Sqrt
theorem t (f : ℝ → ℝ) (h : ∀ x > 0, f x = Real.sqrt x) (g : f ∘ f = Real.sqrt ∘ Real.sqrt) : f (f (-1)) = 0 := by sorry

--! impossible real | vacuous | 
import Mathlib.Analysis.Real.Sqrt
theorem t (x : ℝ) (h : x ^ 2 < 0) (f : ℝ → ℝ) : f x = 0 := by sorry

--! additive real function | false | 
import Mathlib.Analysis.Real.Sqrt
theorem t (f : ℝ → ℝ) (h : ∀ x y, f (x + y) = f x + f y) (x : ℝ) : f x = x := by sorry
