import UnitDistance.FieldShifts
import UnitDistance.DistinctWords

/-! Use coordinates directly. The only nodup premise is on the list of
coordinates. Words are allowed to differ arbitrarily off that list. -/
namespace UnitDistance
open Lean.Grind
variable {K R : Type} [Field K] [CommRing R] {r : Nat}

/-- The list of shifts has no repetitions because the coordinates do not. -/
theorem shiftsNodup {Z : K} (hZ : IsIndeterminate Z)
    (xs : List (Coord r)) (hx : xs.Nodup) : (xs.map (v Z)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hx.2⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact hx.1 ((v_injective hZ he) ▸ hy)

def gridEntries (Z : K) (xs : List (Coord r)) (left right : Coord r → Letter)
    (inv : Coord r → R) : List (Entry K R) :=
  xs.map (fun x => ⟨left x, right x, v Z x, inv x⟩)

variable {ev : Eval R}

/-- Discharge both the distinct-shifts and distinct-words premises of
the previous stage, and transport the inverse equations. -/
theorem gridData (f : Constants K R ev) {Z : K} (hZ : IsIndeterminate Z) (z : R)
    (xs : List (Coord r)) (hx : xs.Nodup)
    (left right : Coord r → Letter) (different : ∃ x ∈ xs, left x ≠ right x)
    (inv : Coord r → R) (units : ∀ x ∈ xs, (1 + z * f.lift (v Z x)) * inv x = 1) :
    let es := gridEntries Z xs left right inv
    (es.map Entry.shift).Nodup ∧ es.map Entry.left ≠ es.map Entry.right ∧
      ∀ a ∈ es, (1 + z * f.lift a.shift) * a.inv = 1 := by
  dsimp only [gridEntries]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    exact shiftsNodup hZ xs hx
  · intro eq
    rw [List.map_map, List.map_map] at eq
    obtain ⟨x,hm,ne⟩ := different
    exact ne (List.map_inj_left.mp eq x hm)
  · intro a ha
    obtain ⟨x,hm,rfl⟩ := List.mem_map.mp ha
    exact units x hm

variable [IsCharP R 0] [NoNatZeroDivisors R]

theorem distinctGridPoles (dom : Integral R) (f : Constants K R ev)
    {Z : K} (hZ : IsIndeterminate Z) (z : R) (ez : ev.at0 z = 0) (nz : z ≠ 0)
    (xs : List (Coord r)) (hx : xs.Nodup)
    (left right : Coord r → Letter) (different : ∃ x ∈ xs, left x ≠ right x)
    (inv : Coord r → R) (units : ∀ x ∈ xs, (1 + z * f.lift (v Z x)) * inv x = 1) :
    let es := gridEntries Z xs left right inv
    pole f z Entry.left es ≠ pole f z Entry.right es := by
  obtain ⟨hs, hw, hu⟩ := gridData f hZ z xs hx left right different inv units
  exact distinctPoles dom f z ez nz _ hs hw hu

/-- The same-layer algebra now uses the actual shifts in the rectangle. -/
theorem sameLayerGrid (dom : Integral R) (f : Constants K R ev)
    {Z : K} (hZ : IsIndeterminate Z) (z : R) (ez : ev.at0 z = 0) (nz : z ≠ 0)
    (xs : List (Coord r)) (hx : xs.Nodup)
    (left right : Coord r → Letter) (different : ∃ x ∈ xs, left x ≠ right x)
    (inv : Coord r → R) (units : ∀ x ∈ xs, (1 + z * f.lift (v Z x)) * inv x = 1)
    (hc : sameCounts (gridEntries Z xs left right inv)) (i : Layer)
    (p q u v' w t : Vec K) (nq : active q) (nw : active w)
    (compat : let es := gridEntries Z xs left right inv
              let r' := rho (es.map (summand f))
              let d := pole f z Entry.right es - pole f z Entry.left es
              wedge
                (column (coeffA R i) (coeffB R i) r' d (f.vec p) (f.vec q) (f.vec u))
                (column (coeffA R i) (coeffB R i) (-r') (-d) (f.vec v') (f.vec w) (f.vec t)) = 0) :
    active q ∧ onLine q p ∧ onLine q q ∧ onLine q u ∧
      onLine q v' ∧ onLine q w ∧ onLine q t := by
  obtain ⟨hs, hw, hu⟩ := gridData f hZ z xs hx left right different inv units
  exact sameLayerDistinct dom ev f z ez nz _ hc hs hw hu i p q u v' w t nq nw compat

end UnitDistance
