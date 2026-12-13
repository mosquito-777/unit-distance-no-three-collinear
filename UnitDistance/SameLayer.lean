import UnitDistance.Diagonal

/-!
The algebraic same-layer lemma in the draft.
The six input columns are fixed by evaluation. The two nonzero X columns
specify activity. The compatibility hypothesis is the two-pole condition.
-/
namespace UnitDistance
open Lean.Grind

variable {R : Type} [CommRing R]

def fixed (e : Eval R) (p : Vec R) := e.at0 p.1 = p.1 ∧ e.at0 p.2 = p.2

theorem wedgeFixed {e : Eval R} {p q : Vec R} (hp : fixed e p) (hq : fixed e q) :
    e.at0 (wedge p q) = wedge p q := by
  unfold wedge
  rw [e.sub, e.mul, e.mul, hp.1, hp.2, hq.1, hq.2]

/-- Evaluate the vector polynomial at δ, with r = hδ.
Calling this at (-r,-d) evaluates the other column at -δ. -/
def column (a b r d : R) (p q u : Vec R) : Vec R :=
  ((b+a*r+r*r)*p.1 + d*(a+2*r)*q.1 + d*d*u.1,
   (b+a*r+r*r)*p.2 + d*(a+2*r)*q.2 + d*d*u.2)

/-- Group the determinant by powers of d without treating r and d as independent
in any ensuing coefficient comparison. -/
theorem expand (a b r d : R) (p q u v w t : Vec R) :
    wedge (column a b r d p q u) (column a b (-r) (-d) v w t) =
    g0 a b r (wedge p v) +
    d * (g1 a b r (wedge p w) (wedge q v) +
    d * (g2 a b r (wedge p t) (wedge q w) (wedge u v) +
    d * (g3 a r (wedge q t) (wedge u w) +
    d * wedge u t))) := by
  unfold column g0 g1 g2 g3 wedge
  grind

theorem rankStep {p q u v w t : Vec R}
    (h00 : wedge p v = 0) (h01 : wedge p w = 0) (h10 : wedge q v = 0) :
    wedge p t * wedge q w * wedge u v = 0 := by
  have h := detZero p q u v w t
  rw [h00, h01, h10] at h
  grind

theorem tailZero (s : LocalData R) {x y : R} (hx : x = 0)
    (h : x + s.d * y = 0) : y = 0 := by
  have hh : s.d * y = 0 := by grind
  exact cancel s.dom s.nd hh

def active (q : Vec R) := q.1 ≠ 0 ∨ q.2 ≠ 0

/-- Pointwise form of the local line conclusion. Over the coefficient field,
the kernel of v ↦ wedge q v is the line through the nonzero q. -/
def commonDirection (p q u v w t : Vec R) : Prop :=
  active q ∧ wedge q p = 0 ∧ wedge q q = 0 ∧ wedge q u = 0 ∧
  wedge q v = 0 ∧ wedge q w = 0 ∧ wedge q t = 0

theorem direction {p q u v w t : Vec R} (dom : Integral R) (nq : active q) (nw : active w)
    (hpw : wedge p w = 0) (hqw : wedge q w = 0) (huw : wedge u w = 0)
    (hqv : wedge q v = 0) (hqt : wedge q t = 0) :
    commonDirection p q u v w t := by
  refine ⟨nq, trans dom nw hqw ?_, ?_, trans dom nw hqw ?_, hqv, hqw, hqt⟩
  · unfold wedge at *
    grind
  · unfold wedge
    grind
  · unfold wedge at *
    grind

variable [NoNatZeroDivisors R]

/-- Main result of this component. No assumption of independence of the
nine functions, and no assumption that r has order exactly one. -/
theorem sameLayer (s : LocalData R) (a b : R)
    (p q u v w t : Vec R)
    (ha : s.ev.at0 a = a) (hb : s.ev.at0 b = b)
    (na : a ≠ 0) (nb : b ≠ 0) (nd : 2*b - a*a ≠ 0)
    (fp : fixed s.ev p) (fq : fixed s.ev q) (fu : fixed s.ev u)
    (fv : fixed s.ev v) (fw : fixed s.ev w) (ft : fixed s.ev t)
    (nq : active q) (nw : active w)
    (compat : wedge (column a b s.r s.d p q u)
                   (column a b (-s.r) (-s.d) v w t) = 0) :
    commonDirection p q u v w t := by
  rw [expand] at compat
  have h00 := diagonal0 s hb nb (wedgeFixed fp fv) compat
  have h1 := tailZero s (by unfold g0; rw [h00]; exact Semiring.mul_zero _) compat
  obtain ⟨h01,h10⟩ := diagonal1 s ha hb na nb nd (wedgeFixed fp fw) (wedgeFixed fq fv) h1
  have h2 := tailZero s (by unfold g1; rw [h01,h10]; grind) h1
  obtain ⟨h02,h11,h20⟩ := diagonal2 s ha hb na nb (wedgeFixed fp ft) (wedgeFixed fq fw)
    (wedgeFixed fu fv) (rankStep h00 h01 h10) h2
  have h3 := tailZero s (by unfold g2; rw [h02,h11,h20]; grind) h2
  obtain ⟨h12,h21⟩ := diagonal3 s ha na (wedgeFixed fq ft) (wedgeFixed fu fw) h3
  exact direction s.dom nq nw h01 h11 h21 h10 h12

end UnitDistance
