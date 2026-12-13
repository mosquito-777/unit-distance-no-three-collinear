import Std

/-!
Algebra used in the same-layer argument. No asymptotic notation is used.
R is intended to be the ring of rational functions in z regular at z = 0,
or K[[z]], with evaluation into the constant subring. It must not be the
whole field with a putative evaluation at its poles.
-/
namespace UnitDistance
open Lean.Grind

variable {R : Type} [CommRing R]

/-- No zero divisors. Left as a hypothesis on the ambient ring. -/
def Integral (R : Type) [CommRing R] : Prop :=
  ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0

theorem cancel {x y : R} (dom : Integral R) (hx : x ≠ 0)
    (h : x * y = 0) : y = 0 :=
  (dom x y h).resolve_left hx

theorem mulNe {x y : R} (dom : Integral R) (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y ≠ 0 :=
  fun h => hy (cancel dom hx h)

/-- The only evaluation laws used in the proof. -/
structure Eval (R : Type) [CommRing R] where
  at0 : R → R
  zero : at0 0 = 0
  two : at0 2 = 2
  add : ∀ x y, at0 (x + y) = at0 x + at0 y
  sub : ∀ x y, at0 (x - y) = at0 x - at0 y
  mul : ∀ x y, at0 (x * y) = at0 x * at0 y

/-- z = 1/h, r = hδ. The order of r at zero need not be exactly one. -/
structure LocalData (R : Type) [CommRing R] where
  ev : Eval R
  dom : Integral R
  z : R
  r : R
  nz : z ≠ 0
  nr : r ≠ 0
  ez : ev.at0 z = 0
  er : ev.at0 r = 0

def LocalData.d (s : LocalData R) := s.z * s.r
theorem LocalData.nd (s : LocalData R) : s.d ≠ 0 :=
  mulNe s.dom s.nz s.nr

/-- Evaluate the head in a nested expression X + z Y = 0. -/
theorem kill {x y t : R} (e : Eval R) (ht : e.at0 t = 0)
    (h : x + t * y = 0) : e.at0 x = 0 := by
  have q := congrArg e.at0 h
  rw [e.add, e.mul, ht, e.zero, Semiring.zero_mul, Semiring.add_zero] at q
  exact q

theorem LocalData.head (s : LocalData R) {x y : R}
    (h : x + s.d * y = 0) : s.ev.at0 x = 0 := by
  apply kill s.ev _ h
  rw [LocalData.d, s.ev.mul, s.ez, Semiring.zero_mul]

/-- Divide by r, then evaluate at zero. -/
theorem LocalData.next (s : LocalData R) {x y : R}
    (h : s.r * x + s.d * y = 0) : s.ev.at0 x = 0 := by
  have h' : s.r * (x + s.z * y) = 0 := by
    unfold LocalData.d at h
    grind
  exact kill s.ev s.ez (cancel s.dom s.nr h')

abbrev Vec (R : Type) := R × R

def wedge (u v : Vec R) : R := u.1 * v.2 - u.2 * v.1

/-- The determinant of the matrix of cross wedges of two triples vanishes.
This is the geometric rank restriction. -/
theorem detZero (p q r u v w : Vec R) :
    wedge p u * (wedge q v * wedge r w - wedge q w * wedge r v) -
    wedge p v * (wedge q u * wedge r w - wedge q w * wedge r u) +
    wedge p w * (wedge q u * wedge r v - wedge q v * wedge r u) = 0 := by
  unfold wedge
  grind

/-- Two vectors parallel to a nonzero vector are parallel to each other. -/
theorem trans (dom : Integral R) {p q r : Vec R}
    (nq : q.1 ≠ 0 ∨ q.2 ≠ 0) (h : wedge p q = 0) (k : wedge q r = 0) :
    wedge p r = 0 := by
  rcases nq with hq | hq
  · apply cancel dom hq
    unfold wedge at *
    grind
  · apply cancel dom hq
    unfold wedge at *
    grind

end UnitDistance
