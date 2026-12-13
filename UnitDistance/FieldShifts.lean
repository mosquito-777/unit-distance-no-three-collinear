import UnitDistance.Shifts

/-! Transfer the formal Laurent statement to field elements. The only
condition on Z is ordinary transcendence over the integers, written
directly with finite coefficient lists indexed by 0,...,n-1. -/
namespace UnitDistance
open Lean.Grind
attribute [local instance] Ring.intCast
variable {K : Type} [Field K] {r : Nat}

/-- Evaluate the first n integer coefficients in increasing powers. -/
def evalIntPoly (Z : K) (a : Nat → Int) : Nat → K
  | 0 => 0
  | n + 1 => evalIntPoly Z a n + Int.cast (a n) * Z^n

/-- No nonzero integer polynomial vanishes at Z. Coefficients with
index ≥ n do not participate in the evaluated polynomial. -/
def IsIndeterminate (Z : K) : Prop :=
  ∀ (n : Nat) (a : Nat → Int), evalIntPoly Z a n = 0 → ∀ k, k < n → a k = 0

def spike (m k : Nat) : Int := if k = m then 1 else 0

theorem evalSpike (Z : K) (m n : Nat) :
    evalIntPoly Z (spike m) n = if m < n then Z^m else 0 := by
  induction n with
  | zero => simp [evalIntPoly]
  | succ n ih =>
    rw [evalIntPoly, ih]
    by_cases eq : n = m
    · subst n
      simp only [spike, if_neg (Nat.lt_irrefl m),
        if_pos (Nat.lt_succ_self m)]
      grind
    · have h : (m < n + 1) ↔ m < n := by omega
      simp only [spike, if_neg eq, h, Ring.intCast_zero, Semiring.zero_mul,
        Semiring.add_zero]

theorem evalPlus (Z : K) (a b : Nat → Int) (n : Nat) :
    evalIntPoly Z (fun k => a k + b k) n =
    evalIntPoly Z a n + evalIntPoly Z b n := by
  induction n with
  | zero => simp only [evalIntPoly]; grind
  | succ n ih =>
    rw [evalIntPoly, evalIntPoly, evalIntPoly, ih, Ring.intCast_add]
    grind

theorem evalMinus (Z : K) (a b : Nat → Int) (n : Nat) :
    evalIntPoly Z (fun k => a k - b k) n =
    evalIntPoly Z a n - evalIntPoly Z b n := by
  induction n with
  | zero => simp only [evalIntPoly]; grind
  | succ n ih =>
    rw [evalIntPoly, evalIntPoly, evalIntPoly, ih, Ring.intCast_sub]
    grind

theorem IsIndeterminate.powerNe {Z : K} (hZ : IsIndeterminate Z) (m : Nat) :
    Z^m ≠ 0 := by
  intro hz
  have h : evalIntPoly Z (spike m) (m+1) = 0 := by
    rw [evalSpike, if_pos (Nat.lt_succ_self m), hz]
  have h' := hZ _ _ h m (Nat.lt_succ_self m)
  simp [spike] at h'

/-- The shift of the manuscript with an actual integer exponent. -/
def v (Z : K) (x : Coord r) : K :=
  Z^x.i + Z^x.j + Z^(-((x.i : Int) + (x.j : Int)))

/-- Coefficients after multiplication by the common factor Z^(3*r). -/
def cleared (x : Coord r) (k : Nat) : Int :=
  spike (3*r+x.i) k + spike (3*r+x.j) k + spike (3*r-(x.i+x.j)) k

theorem clearedCoeff (x : Coord r) (k : Nat) :
    cleared x k = formalV x ((k : Int) - ((3*r : Nat) : Int)) := by
  have h1 := x.mid
  have h2 := x.hi
  have hi : k = 3*r+x.i ↔ (k:Int) - ((3*r : Nat) : Int) = (x.i:Int) := by omega
  have hj : k = 3*r+x.j ↔ (k:Int) - ((3*r : Nat) : Int) = (x.j:Int) := by omega
  have hn : k = 3*r-(x.i+x.j) ↔
      (k:Int) - ((3*r : Nat) : Int) = -((x.i:Int)+(x.j:Int)) := by omega
  simp only [cleared, spike, formalV, monoCoeff, hi, hj, hn]

theorem evalCleared {Z : K} (hZ : IsIndeterminate Z) (x : Coord r) :
    evalIntPoly Z (cleared x) (5*r+1) = Z^(3*r) * v Z x := by
  have hi := x.mid
  have hj := x.hi
  have hl : x.i + x.j ≤ 3*r := by omega
  have inv : Z^(3*r) * (Z^(x.i+x.j))⁻¹ = Z^(3*r-(x.i+x.j)) := by
    calc
      _ = (Z^(3*r-(x.i+x.j)) * Z^(x.i+x.j)) * (Z^(x.i+x.j))⁻¹ := by
        rw [← Semiring.pow_add, Nat.sub_add_cancel hl]
      _ = _ := by
        rw [Semiring.mul_assoc, Field.mul_inv_cancel (hZ.powerNe _), Semiring.mul_one]
  unfold cleared
  rw [evalPlus, evalPlus, evalSpike, evalSpike, evalSpike,
      if_pos (show 3*r+x.i < 5*r+1 by omega),
      if_pos (show 3*r+x.j < 5*r+1 by omega),
      if_pos (show 3*r-(x.i+x.j) < 5*r+1 by omega)]
  unfold v
  rw [Field.zpow_neg, ← Int.natCast_add, Field.zpow_natCast,
      Semiring.pow_add, Semiring.pow_add]
  grind

/-- Transcendence is used on a single ordinary polynomial of degree at most 5r. -/
theorem v_injective {Z : K} (hZ : IsIndeterminate Z) {x y : Coord r}
    (h : v Z x = v Z y) : x = y := by
  have zero : evalIntPoly Z (fun k => cleared x k - cleared y k) (5*r+1) = 0 := by
    rw [evalMinus, evalCleared hZ, evalCleared hZ, h]
    grind
  have read (m : Nat) (hm : m ≤ 2*r) : formalV x m = formalV y m := by
    have eq := hZ _ _ zero (3*r+m) (by omega)
    rw [clearedCoeff, clearedCoeff,
        show ((3*r + m : Nat) : Int) - ((3*r : Nat) : Int) = (m:Int) by omega] at eq
    omega
  exact recoverCoord x y (read x.i (by have := x.mid; omega)) (read x.j x.hi)

theorem v_ne {Z : K} (hZ : IsIndeterminate Z) {x y : Coord r} (h : x ≠ y) :
    v Z x ≠ v Z y := fun eq => h (v_injective hZ eq)

end UnitDistance
