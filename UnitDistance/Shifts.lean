import Std

/-! Formal Laurent polynomials for the shifts in the manuscript.
An integer coefficient function records the coefficient of every integer
power. The three displayed monomials have finite support. -/
namespace UnitDistance
open Lean.Grind

/-- A coordinate of the full rectangle. The strict separation of the two
positive index ranges matters because the formula is symmetric in i,j. -/
structure Coord (r : Nat) where
  i : Nat
  j : Nat
  lo : 1 ≤ i
  mid : i ≤ r
  high : r < j
  hi : j ≤ 2 * r
  deriving DecidableEq

variable {r : Nat}

/-- Coefficient of the Laurent monomial Z^k at exponent n. -/
def monoCoeff (k n : Int) : Int := if n = k then 1 else 0

/-- All coefficients of Z^i + Z^j + Z^(-i-j), indexed by ℤ. -/
def formalV (x : Coord r) (n : Int) : Int :=
  monoCoeff (x.i : Int) n + monoCoeff (x.j : Int) n +
  monoCoeff (-((x.i : Int) + (x.j : Int))) n

theorem readI (x : Coord r) (m : Nat) (lo : 1 ≤ m) (hi : m ≤ r) :
    formalV x m = if m = x.i then 1 else 0 := by
  have ax := x.high
  have hj : (m : Int) ≠ (x.j : Int) := by omega
  have hn : (m : Int) ≠ -((x.i : Int) + (x.j : Int)) := by omega
  simp [formalV, monoCoeff, hj, hn] <;> split <;> split <;> omega

theorem readJ (x : Coord r) (m : Nat) (hi : r < m) :
    formalV x m = if m = x.j then 1 else 0 := by
  have ax := x.mid
  have hp : (m : Int) ≠ (x.i : Int) := by omega
  have hn : (m : Int) ≠ -((x.i : Int) + (x.j : Int)) := by omega
  simp [formalV, monoCoeff, hp, hn] <;> split <;> split <;> omega

/-- Agreement at just the two positive exponents of x recovers both
coordinates, without any assumption about a field or transcendence. -/
theorem recoverCoord (x y : Coord r)
    (hi : formalV x x.i = formalV y x.i)
    (hj : formalV x x.j = formalV y x.j) : x = y := by
  rw [readI x x.i x.lo x.mid, readI y x.i x.lo x.mid] at hi
  rw [readJ x x.j x.high, readJ y x.j x.high] at hj
  have ei : x.i = y.i := by split at hi <;> split at hi <;> omega
  have ej : x.j = y.j := by split at hj <;> split at hj <;> omega
  cases x
  cases y
  simp_all

/-- Unconditional injectivity as formal Laurent coefficient functions. -/
theorem formalV_injective (x y : Coord r) (h : formalV x = formalV y) : x = y :=
  recoverCoord x y (congrFun h x.i) (congrFun h x.j)

theorem formalV_ne {x y : Coord r} (h : x ≠ y) : formalV x ≠ formalV y :=
  fun he => h (formalV_injective x y he)

end UnitDistance
