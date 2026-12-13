import UnitDistance.Local

/-! The five groups with fixed j+k in (6) of the English draft.
For i fixed, a = A_i, b = B_i, and x,y,w are the entries in that group.
The coefficients of the cross wedges are fixed by the evaluation at zero.
Each proof allows an arbitrary tail t from the higher groups. -/
namespace UnitDistance
open Lean.Grind
variable {R : Type} [CommRing R]

def g0 (a b r x : R) :=
  (b + a*r + r*r) * (b - a*r + r*r) * x

def g1 (a b r x y : R) :=
  (a + 2*r) * (b - a*r + r*r) * y - (b + a*r + r*r) * (a - 2*r) * x

def g2 (a b r x y w : R) :=
  (b + a*r + r*r) * x - (a + 2*r) * (a - 2*r) * y + (b - a*r + r*r) * w

def g3 (a r x y : R) := (a + 2*r) * x - (a - 2*r) * y

theorem diagonal0 (s : LocalData R) {a b x t : R}
    (hb : s.ev.at0 b = b) (nb : b ≠ 0) (hx : s.ev.at0 x = x)
    (h : g0 a b s.r x + s.d * t = 0) : x = 0 := by
  have q := s.head h
  simp only [g0, s.ev.add, s.ev.sub, s.ev.mul, s.er, hb, hx] at q
  apply cancel s.dom (mulNe s.dom nb nb)
  grind

variable [NoNatZeroDivisors R]

theorem diagonal1 (s : LocalData R) {a b x y t : R}
    (ha : s.ev.at0 a = a) (hb : s.ev.at0 b = b)
    (na : a ≠ 0) (nb : b ≠ 0) (nd : 2*b - a*a ≠ 0)
    (hx : s.ev.at0 x = x) (hy : s.ev.at0 y = y)
    (h : g1 a b s.r x y + s.d * t = 0) : x = 0 ∧ y = 0 := by
  have q := s.head h
  simp only [g1, s.ev.add, s.ev.sub, s.ev.mul, s.ev.two, s.er, ha, hb, hx, hy] at q
  have eq : y - x = 0 := by
    apply cancel s.dom (mulNe s.dom na nb)
    grind
  have eq' : y = x := by grind
  have fact : g1 a b s.r x y =
      s.r * (2 * ((2*b - a*a) + 2*s.r*s.r) * x) := by
    rw [eq']
    unfold g1
    grind
  rw [fact] at h
  have q' := s.next h
  simp only [s.ev.add, s.ev.sub, s.ev.mul, s.ev.two, s.er, ha, hb, hx] at q'
  have xx : x = 0 := by
    apply cancel s.dom nd
    grind
  exact ⟨xx, eq'.trans xx⟩

theorem diagonal2 (s : LocalData R) {a b x y w t : R}
    (ha : s.ev.at0 a = a) (hb : s.ev.at0 b = b)
    (na : a ≠ 0) (nb : b ≠ 0)
    (hx : s.ev.at0 x = x) (hy : s.ev.at0 y = y) (hw : s.ev.at0 w = w)
    (rank : x * y * w = 0)
    (h : g2 a b s.r x y w + s.d * t = 0) : x = 0 ∧ y = 0 ∧ w = 0 := by
  have q := s.head h
  simp only [g2, s.ev.add, s.ev.sub, s.ev.mul, s.ev.two, s.er, ha, hb, hx, hy, hw] at q
  have const : b * (x + w) - a*a*y = 0 := by grind
  have fact : g2 a b s.r x y w =
      s.r * (a*(x-w) + s.r*(x+w+2*2*y)) := by
    unfold g2
    grind
  rw [fact] at h
  have q' := s.next h
  simp only [s.ev.add, s.ev.sub, s.ev.mul, s.ev.two, s.er, ha, hx, hw, hy] at q'
  have eq : x - w = 0 := by
    apply cancel s.dom na
    grind
  have xx : x = 0 := by
    by_cases nx : x = 0
    · exact nx
    have nw : w ≠ 0 := by grind
    have yy : y = 0 := by
      apply cancel s.dom nx
      apply cancel s.dom nw
      grind
    apply cancel s.dom nb
    grind
  have yy : y = 0 := by
    apply cancel s.dom (mulNe s.dom na na)
    grind
  exact ⟨xx, yy, by grind⟩

theorem diagonal3 (s : LocalData R) {a x y t : R}
    (ha : s.ev.at0 a = a) (na : a ≠ 0)
    (hx : s.ev.at0 x = x) (hy : s.ev.at0 y = y)
    (h : g3 a s.r x y + s.d * t = 0) : x = 0 ∧ y = 0 := by
  have q := s.head h
  simp only [g3, s.ev.add, s.ev.sub, s.ev.mul, s.ev.two, s.er, ha, hx, hy] at q
  have eq : x - y = 0 := by
    apply cancel s.dom na
    grind
  have fact : g3 a s.r x y = s.r * (2 * 2 * x) := by
    unfold g3
    grind
  rw [fact] at h
  have q' := s.next h
  simp only [s.ev.mul, s.ev.two, hx] at q'
  grind

end UnitDistance
