import UnitDistance.Separation

/-! Distinct words give distinct pole positions. No assumption that the
words have the same composition is needed for this part. -/
namespace UnitDistance
open Lean.Grind
variable {R K : Type} [CommRing R] [Field K] {e : Eval R}

theorem liftedShifts (f : Constants K R e) (xs : List (Entry K R))
    (h : (xs.map Entry.shift).Nodup) :
    ((xs.map (summand f)).map Term.v).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    rw [List.map_map] at hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    apply h.1
    exact List.mem_map.mpr ⟨y, hy, f.inj he⟩

/-- After z=1/h, the pole is z times the finite sum below. -/
def pole (f : Constants K R e) (z : R) (side : Entry K R → Letter) :
    List (Entry K R) → R
  | [] => 0
  | x::xs => z * f.lift (weight K (side x)) * x.inv + pole f z side xs

theorem poleSub (f : Constants K R e) (z : R) (xs : List (Entry K R)) :
    pole f z Entry.right xs - pole f z Entry.left xs =
    z * rho (xs.map (summand f)) := by
  induction xs with
  | nil => simp only [pole, List.map_nil, rho]; grind
  | cons x xs ih =>
    rw [pole, pole, List.map_cons, rho]
    simp only [summand, f.sub]
    grind

variable [IsCharP R 0]

/-- Distinguish 0,1,3 using only the characteristic of the target.
The constants structure need not postulate preservation of 1. -/
theorem lettersSeparate (dom : Integral R) (f : Constants K R e) (x y : Letter)
    (h : f.lift (weight K x - weight K y) = 0) : x = y := by
  have ne : f.lift 1 ≠ 0 := by
    intro he
    exact Field.zero_ne_one (f.inj (f.zero.trans he.symm))
  have one : f.lift 1 = 1 := by
    have hm := f.mul 1 1
    rw [Semiring.mul_one] at hm
    have hh : f.lift 1 - 1 = 0 := by
      apply cancel dom ne
      grind
    grind
  have three : f.lift 3 = 3 := by
    have aa : (3:K) = 1 - (0 - 1) - (0 - 1) := by grind
    rw [aa, f.sub, f.sub, f.sub, one, f.zero]
    grind
  rw [f.sub] at h
  cases x <;> cases y <;> simp only [weight, f.zero, one, three] at h <;> grind

variable [NoNatZeroDivisors R]

theorem wordDifferenceNe (dom : Integral R) (f : Constants K R e)
    (z : R) (ez : e.at0 z = 0) (nz : z ≠ 0)
    (xs : List (Entry K R)) (distinct : (xs.map Entry.shift).Nodup)
    (words : xs.map Entry.left ≠ xs.map Entry.right)
    (units : ∀ x ∈ xs, (1 + z * f.lift x.shift) * x.inv = 1) :
    z * rho (xs.map (summand f)) ≠ 0 := by
  intro h
  have valid : ∀ y ∈ xs.map (summand f), Term.valid e z y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨f.const _,units x hx⟩
  have fv : ∀ y ∈ xs.map (summand f), e.at0 y.v = y.v := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact f.const _
  have all := reciprocalIndependent dom e z ez nz _ (liftedShifts f xs distinct)
    valid fv (cancel dom nz h)
  apply words
  apply List.map_congr_left
  intro x hx
  exact (lettersSeparate dom f x.right x.left
    (all (summand f x) (List.mem_map.mpr ⟨x,hx,rfl⟩))).symm

theorem distinctPoles (dom : Integral R) (f : Constants K R e)
    (z : R) (ez : e.at0 z = 0) (nz : z ≠ 0)
    (xs : List (Entry K R)) (distinct : (xs.map Entry.shift).Nodup)
    (words : xs.map Entry.left ≠ xs.map Entry.right)
    (units : ∀ x ∈ xs, (1 + z * f.lift x.shift) * x.inv = 1) :
    pole f z Entry.left xs ≠ pole f z Entry.right xs := by
  intro eq
  apply wordDifferenceNe dom f z ez nz xs distinct words units
  rw [← poleSub, eq]
  grind

/-- The same-layer conclusion with actual pole differences and word data.
Distinctness of the pole positions is now proved inside the theorem. -/
theorem sameLayerDistinct (dom : Integral R) (ev : Eval R) (f : Constants K R ev)
    (z : R) (ez : ev.at0 z = 0) (nz : z ≠ 0)
    (xs : List (Entry K R)) (hc : sameCounts xs)
    (distinct : (xs.map Entry.shift).Nodup)
    (words : xs.map Entry.left ≠ xs.map Entry.right)
    (units : ∀ x ∈ xs, (1 + z * f.lift x.shift) * x.inv = 1)
    (i : Layer)
    (p q u v w t : Vec K) (nq : active q) (nw : active w)
    (compat : let r := rho (xs.map (summand f))
              let d := pole f z Entry.right xs - pole f z Entry.left xs
              wedge
                (column (coeffA R i) (coeffB R i) r d (f.vec p) (f.vec q) (f.vec u))
                (column (coeffA R i) (coeffB R i) (-r) (-d) (f.vec v) (f.vec w) (f.vec t)) = 0) :
    active q ∧ onLine q p ∧ onLine q q ∧ onLine q u ∧
      onLine q v ∧ onLine q w ∧ onLine q t := by
  have diff := wordDifferenceNe dom f z ez nz xs distinct words units
  apply sameLayerWords dom ev f z ez xs hc units diff i p q u v w t nq nw
  rw [poleSub] at compat
  exact compat

end UnitDistance
