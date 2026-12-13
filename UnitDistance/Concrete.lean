import UnitDistance.Grid
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! The coefficient field and the local ring at infinity.
The embedding into K[[z]] is used only for expressions regular at z = 0.
No value is assigned there to an arbitrary rational function. -/

noncomputable section
namespace UnitDistance.Model

abbrev K := RatFunc ℚ
abbrev R := PowerSeries K
open Polynomial

instance charK : CharZero K where
  cast_injective a b h := by
    have H : (a : ℚ[X]) = (b : ℚ[X]) := by
      apply RatFunc.algebraMap_injective ℚ
      simpa only [map_natCast] using h
    exact Nat.cast_injective H

instance charR : CharZero R where
  cast_injective a b h := by
    have H := congrArg PowerSeries.constantCoeff h
    simpa using H

instance nzd : Lean.Grind.NoNatZeroDivisors R where
  no_nat_zero_divisors k a b hk he := by
    change k • a = k • b at he
    rw [nsmul_eq_mul, nsmul_eq_mul] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk) he

def Z : K := algebraMap ℚ[X] K X

theorem eval_as_poly (a : ℕ → ℤ) (n : ℕ) :
    evalIntPoly Z a n = algebraMap ℚ[X] K
      (∑ k ∈ Finset.range n, C (a k : ℚ) * X ^ k) := by
  induction n with
  | zero => simp [evalIntPoly]
  | succ n ih =>
    rw [evalIntPoly, ih, Finset.sum_range_succ, map_add, map_mul, map_pow]
    simp [Z]

theorem Z_indeterminate : IsIndeterminate Z := by
  intro n a h k hk
  rw [eval_as_poly] at h
  have he := (RatFunc.algebraMap_injective ℚ) (h.trans (map_zero _).symm)
  have hc := congrArg (fun p : ℚ[X] => p.coeff k) he
  simpa [finset_sum_coeff, coeff_C_mul_X_pow, hk] using hc

def z : R := PowerSeries.X
def ι : K →+* R := PowerSeries.C

theorem integral : Integral R := fun _ _ h => mul_eq_zero.mp h

def atZero : Eval R where
  at0 := ι.comp PowerSeries.constantCoeff
  zero := map_zero _
  two := by rw [show (2 : R) = 1 + 1 by ring, map_add, map_one]
  add := map_add _
  sub := map_sub _
  mul := map_mul _

def scalars : Constants K R atZero where
  lift := ι
  inj h := PowerSeries.C_injective h
  zero := map_zero _
  mul := map_mul _
  sub := map_sub _
  const x := by simp [atZero, ι]

theorem z_ne : z ≠ 0 := PowerSeries.X_ne_zero
theorem eval_z : atZero.at0 z = 0 := by simp [atZero, z]

variable {r : ℕ}

def recip (e : Coord r) : R := (1 + z * ι (v Z e))⁻¹

theorem unit_recip (e : Coord r) :
    (1 + z * scalars.lift (v Z e)) * recip e = 1 := by
  unfold recip
  change (1 + z * ι (v Z e)) * _ = 1
  apply PowerSeries.mul_inv_cancel
  simp [z]

def pos (xs : List (Coord r)) (w : Coord r → Letter) : R :=
  (xs.map fun e => z * ι (weight K (w e)) * recip e).sum

theorem left_pos (xs : List (Coord r)) (p q : Coord r → Letter) :
    pole scalars z Entry.left (gridEntries Z xs p q recip) = pos xs p := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change _ + pole scalars z Entry.left (gridEntries Z l p q recip) = _
    rw [ih, pos, pos, List.map_cons, List.sum_cons]
    rfl

theorem right_pos (xs : List (Coord r)) (p q : Coord r → Letter) :
    pole scalars z Entry.right (gridEntries Z xs p q recip) = pos xs q := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change _ + pole scalars z Entry.right (gridEntries Z l p q recip) = _
    rw [ih, pos, pos, List.map_cons, List.sum_cons]
    rfl

theorem pos_ne (xs : List (Coord r)) (hx : xs.Nodup)
    (p q : Coord r → Letter) (h : ∃ e ∈ xs, p e ≠ q e) : pos xs p ≠ pos xs q := by
  have H := distinctGridPoles integral scalars Z_indeterminate z eval_z z_ne xs hx p q h
    recip (fun e _ => unit_recip e)
  simpa only [left_pos, right_pos] using H

end UnitDistance.Model
