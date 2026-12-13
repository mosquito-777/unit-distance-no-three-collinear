import UnitDistance.Poles

/-! Move the conclusion back to the coefficient field. The ambient ring
of expressions regular at zero does not itself need to be a field. -/
namespace UnitDistance
open Lean.Grind

variable {K R : Type} [Field K] [CommRing R]

/-- A faithful embedding of the coefficient field, fixed by evaluation.
The proof uses only the operations below. -/
structure Constants (K R : Type) [Field K] [CommRing R] (e : Eval R) where
  lift : K → R
  inj : ∀ {x y}, lift x = lift y → x = y
  zero : lift 0 = 0
  mul : ∀ x y, lift (x * y) = lift x * lift y
  sub : ∀ x y, lift (x - y) = lift x - lift y
  const : ∀ x, e.at0 (lift x) = lift x

variable {e : Eval R}

def Constants.vec (f : Constants K R e) (v : Vec K) : Vec R :=
  (f.lift v.1, f.lift v.2)

theorem Constants.isFixed (f : Constants K R e) (v : Vec K) : fixed e (f.vec v) :=
  ⟨f.const v.1, f.const v.2⟩

theorem Constants.preserve (f : Constants K R e) {v : Vec K} (h : active v) :
    active (f.vec v) := by
  rcases h with hx|hy
  · exact Or.inl (fun q => hx (f.inj (q.trans f.zero.symm)))
  · exact Or.inr (fun q => hy (f.inj (q.trans f.zero.symm)))

theorem Constants.reflect (f : Constants K R e) {p v : Vec K}
    (h : wedge (f.vec p) (f.vec v) = 0) : wedge p v = 0 := by
  apply f.inj
  unfold wedge
  rw [f.sub, f.mul, f.mul, f.zero]
  exact h

/-- A coefficient-field multiple, even when the target is zero. -/
def onLine (p v : Vec K) := ∃ c : K, v.1 = c * p.1 ∧ v.2 = c * p.2

theorem onLineOfWedge {p v : Vec K} (hp : active p) (h : wedge p v = 0) :
    onLine p v := by
  unfold wedge at h
  rcases hp with hx|hy
  · have inv := Field.mul_inv_cancel hx
    refine ⟨v.1 * p.1⁻¹, ?_, ?_⟩ <;> grind
  · have inv := Field.mul_inv_cancel hy
    refine ⟨v.2 * p.2⁻¹, ?_, ?_⟩ <;> grind

variable [NoNatZeroDivisors R] [IsCharP R 0]

/-- Algebraic part of the same-layer lemma, with scalar witnesses in K.
The nonzero column q is X_p in the manuscript. No independence of the nine
coefficient functions is assumed. -/
theorem sameLayerLine (dom : Integral R) (ev : Eval R) (f : Constants K R ev)
    (z : R) (ez : ev.at0 z = 0)
    (ts : List (Term R)) (hts : ∀ t ∈ ts, Term.valid ev z t)
    (bal : balance ts = 0) (diff : z * rho ts ≠ 0) (i : Layer)
    (p q u v w t : Vec K) (nq : active q) (nw : active w)
    (compat : wedge
        (column (coeffA R i) (coeffB R i) (rho ts) (z * rho ts) (f.vec p) (f.vec q) (f.vec u))
        (column (coeffA R i) (coeffB R i) (-(rho ts)) (-(z * rho ts)) (f.vec v) (f.vec w) (f.vec t)) = 0) :
    active q ∧ onLine q p ∧ onLine q q ∧ onLine q u ∧
      onLine q v ∧ onLine q w ∧ onLine q t := by
  have h := sameLayerOfPoles dom ev z ez ts hts bal diff i
    (f.vec p) (f.vec q) (f.vec u) (f.vec v) (f.vec w) (f.vec t)
    (f.isFixed p) (f.isFixed q) (f.isFixed u) (f.isFixed v) (f.isFixed w) (f.isFixed t)
    (f.preserve nq) (f.preserve nw) compat
  obtain ⟨_,hp,hq,hu,hv,hw,ht⟩ := h
  exact ⟨nq, onLineOfWedge nq (f.reflect hp), onLineOfWedge nq (f.reflect hq),
    onLineOfWedge nq (f.reflect hu), onLineOfWedge nq (f.reflect hv),
    onLineOfWedge nq (f.reflect hw), onLineOfWedge nq (f.reflect ht)⟩

end UnitDistance
