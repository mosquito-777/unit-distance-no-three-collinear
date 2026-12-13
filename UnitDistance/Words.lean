import UnitDistance.Coefficients

/-! Obtain balance from the concrete ternary alphabet and equal letter counts.
An entry is a coordinate of the two sites, together with a coefficient and
a proposed reciprocal in the local ring. -/
namespace UnitDistance
open Lean.Grind
variable {K R : Type} [Field K] [CommRing R]
inductive Letter
  | zero | one | two
  deriving DecidableEq

structure Entry (K R : Type) where
  left : Letter
  right : Letter
  shift : K
  inv : R

def weight (K : Type) [Field K] : Letter → K
  | .zero => 0
  | .one => 1
  | .two => 3

def count (u : Entry K R → Letter) (j : Letter) : List (Entry K R) → Nat
  | [] => 0
  | a :: l => if u a = j then Nat.succ (count u j l) else count u j l

def sameCounts (xs : List (Entry K R)) : Prop :=
  ∀ j, count Entry.left j xs = count Entry.right j xs

variable {e : Eval R}

def summand (f : Constants K R e) (x : Entry K R) : Term R :=
  ⟨f.lift (weight K x.right - weight K x.left), f.lift x.shift, x.inv⟩

def copies (v : R) : Nat → R
  | 0 => 0
  | .succ n => v + copies v n

def total (f : Constants K R e) (u : Entry K R → Letter) (xs : List (Entry K R)) :=
  copies (f.lift 1) (count u .one xs) + copies (f.lift 3) (count u .two xs)

theorem totalCons (f : Constants K R e) (u : Entry K R → Letter)
    (x : Entry K R) (xs : List (Entry K R)) :
    total f u (x :: xs) = f.lift (weight K (u x)) + total f u xs := by
  cases h : u x <;> simp [total, count, h, weight, copies, f.zero] <;> grind

theorem balanceSum (f : Constants K R e) (xs : List (Entry K R)) :
    balance (xs.map (summand f)) = total f Entry.right xs - total f Entry.left xs := by
  induction xs with
  | nil =>
    simp only [List.map_nil, balance, total, count, copies]
    grind
  | cons x xs ih =>
    rw [List.map_cons, balance, ih, totalCons, totalCons]
    simp only [summand, f.sub]
    grind

theorem balanceOfCounts (f : Constants K R e) (xs : List (Entry K R)) (hc : sameCounts xs) :
    balance (xs.map (summand f)) = 0 := by
  rw [balanceSum]
  unfold total
  rw [hc .one, hc .two]
  grind

variable [NoNatZeroDivisors R] [IsCharP R 0]

/-- Same-layer algebra from two words of the same composition.
The rational function instantiation, distinctness of poles and derivation
of compatibility are separate proof obligations. -/
theorem sameLayerWords (dom : Integral R) (ev : Eval R) (f : Constants K R ev)
    (z : R) (ez : ev.at0 z = 0)
    (xs : List (Entry K R)) (hc : sameCounts xs)
    (units : ∀ x ∈ xs, (1 + z * f.lift x.shift) * x.inv = 1)
    (diff : z * rho (xs.map (summand f)) ≠ 0) (i : Layer)
    (p q u v w t : Vec K) (nq : active q) (nw : active w)
    (compat : let r := rho (xs.map (summand f))
              wedge
                (column (coeffA R i) (coeffB R i) r (z*r) (f.vec p) (f.vec q) (f.vec u))
                (column (coeffA R i) (coeffB R i) (-r) (-(z*r)) (f.vec v) (f.vec w) (f.vec t)) = 0) :
    active q ∧ onLine q p ∧ onLine q q ∧ onLine q u ∧
      onLine q v ∧ onLine q w ∧ onLine q t := by
  have valid : ∀ y ∈ xs.map (summand f), Term.valid ev z y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨f.const _, units x hx⟩
  exact sameLayerLine dom ev f z ez _ valid (balanceOfCounts f xs hc) diff i
    p q u v w t nq nw compat

end UnitDistance
