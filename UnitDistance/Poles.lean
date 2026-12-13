import UnitDistance.SameLayer

/-! The same-layer lemma with a finite list of pole differences.
The coefficient c of one term means c_{q(e)} - c_{p(e)}. At z=1/h,
rho is the sum of c/(1+z*v) and delta = z*rho. The regular local ring
must contain these inverses. We do not assert that evaluation extends
over all rational functions. -/
namespace UnitDistance
open Lean.Grind
variable {R : Type} [CommRing R]

structure Term (R : Type) where
  c : R
  v : R
  inv : R

def Term.valid (e : Eval R) (z : R) (t : Term R) :=
  e.at0 t.c = t.c ∧ (1 + z * t.v) * t.inv = 1

def rho : List (Term R) → R
  | [] => 0
  | t :: ts => t.c * t.inv + rho ts

def balance : List (Term R) → R
  | [] => 0
  | t :: ts => t.c + balance ts

variable [NoNatZeroDivisors R]

theorem evalOne (e : Eval R) : e.at0 1 = 1 := by
  have q := e.add 1 1
  have hh : (1:R) + 1 = 2 := by grind
  rw [hh, e.two] at q
  grind

theorem evalRho (e : Eval R) (z : R) (ez : e.at0 z = 0)
    (ts : List (Term R)) (hts : ∀ t ∈ ts, Term.valid e z t) :
    e.at0 (rho ts) = balance ts := by
  induction ts with
  | nil => exact e.zero
  | cons t ts ih =>
    obtain ⟨hc,hi⟩ := hts t (by simp)
    have h := congrArg e.at0 hi
    rw [e.mul, e.add, e.mul, ez, evalOne e] at h
    have h1 : e.at0 t.inv = 1 := by grind
    have rest := ih (fun x hx => hts x (by simp [hx]))
    rw [rho, balance, e.add, e.mul, hc, h1, Semiring.mul_one, rest]

inductive Layer
  | first | second | third

def coeffA (R : Type) [CommRing R] : Layer → R
  | .first => -4
  | .second => -1
  | .third => 5

def coeffB (R : Type) [CommRing R] : Layer → R
  | .first => 3
  | .second => -2
  | .third => 6

variable [IsCharP R 0]

theorem coeffs (e : Eval R) (i : Layer) :
    e.at0 (coeffA R i) = coeffA R i ∧ e.at0 (coeffB R i) = coeffB R i ∧
    coeffA R i ≠ 0 ∧ coeffB R i ≠ 0 ∧ 2*coeffB R i - coeffA R i*coeffA R i ≠ 0 := by
  have t1 := evalOne e
  have t2 := e.two
  have t3 : e.at0 3 = 3 := by
    have h := e.add 1 2
    rw [show (1:R)+2=3 by grind] at h
    grind
  have t4 : e.at0 4 = 4 := by
    have h := e.add 2 2
    rw [show (2:R)+2=4 by grind] at h
    grind
  have t5 : e.at0 5 = 5 := by
    have h := e.add 2 3
    rw [show (2:R)+3=5 by grind] at h
    grind
  have t6 : e.at0 6 = 6 := by
    have h := e.add 3 3
    rw [show (3:R)+3=6 by grind] at h
    grind
  have tn : ∀ x, e.at0 (-x) = -e.at0 x := by
    intro x
    have h := e.sub 0 x
    rw [show (0:R) - x = -x by grind, e.zero] at h
    grind
  cases i <;> simp only [coeffA, coeffB, tn, t1, t2, t3, t4, t5, t6] <;> clear tn <;> grind

/-- If the pole difference is nonzero, the coefficients balance and the
compatibility equation holds, all six vectors are parallel to q. -/
theorem sameLayerOfPoles (dom : Integral R) (e : Eval R) (z : R) (ez : e.at0 z = 0)
    (ts : List (Term R)) (hts : ∀ t ∈ ts, Term.valid e z t)
    (bal : balance ts = 0) (diff : z * rho ts ≠ 0) (i : Layer)
    (p q u v w t : Vec R)
    (fp : fixed e p) (fq : fixed e q) (fu : fixed e u)
    (fv : fixed e v) (fw : fixed e w) (ft : fixed e t)
    (nq : active q) (nw : active w)
    (compat : wedge
        (column (coeffA R i) (coeffB R i) (rho ts) (z * rho ts) p q u)
        (column (coeffA R i) (coeffB R i) (-(rho ts)) (-(z * rho ts)) v w t) = 0) :
    commonDirection p q u v w t := by
  have nz : z ≠ 0 := fun h => diff (by rw [h, Semiring.zero_mul])
  have nr : rho ts ≠ 0 := fun h => diff (by rw [h, Semiring.mul_zero])
  have er := (evalRho e z ez ts hts).trans bal
  let s : LocalData R := ⟨e,dom,z,rho ts,nz,nr,ez,er⟩
  obtain ⟨ha,hb,na,nb,nd⟩ := coeffs e i
  exact sameLayer s (coeffA R i) (coeffB R i) p q u v w t ha hb na nb nd
    fp fq fu fv fw ft nq nw compat

end UnitDistance
