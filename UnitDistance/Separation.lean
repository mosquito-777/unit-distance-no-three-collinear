import UnitDistance.Words

/-! Finite independence of reciprocal linear functions over the constants.
Only evaluation at zero is used. No inverse of a shift, and no evaluation
at a nonzero point of a formal series, is required. -/
namespace UnitDistance
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Multiply each coefficient by the difference of its shift and a. -/
def eliminate (a : R) (t : Term R) : Term R := {t with c := (t.v - a) * t.c}

/-- z times the new sum plus (1+z*a) times the old sum is the sum
of the old coefficients. -/
theorem eliminationStep (z a : R) (ts : List (Term R))
    (hinv : ∀ t ∈ ts, (1+z*t.v)*t.inv = 1) :
    z * rho (ts.map (eliminate a)) + (1+z*a) * rho ts = balance ts := by
  induction ts with
  | nil => simp only [List.map_nil, rho, balance]; grind
  | cons x xs ih =>
    have h := hinv x (by simp)
    have tail := ih (fun t ht => hinv t (by simp [ht]))
    rw [List.map_cons, rho, rho, balance]
    simp only [eliminate]
    grind

variable [NoNatZeroDivisors R]

theorem reciprocalIndependent (dom : Integral R) (e : Eval R) (z : R)
    (ez : e.at0 z = 0) (nz : z ≠ 0)
    (ts : List (Term R)) (distinct : (ts.map Term.v).Nodup)
    (valid : ∀ t ∈ ts, Term.valid e z t)
    (fixedV : ∀ t ∈ ts, e.at0 t.v = t.v)
    (rel : rho ts = 0) : ∀ t ∈ ts, t.c = 0 := by
  have bal : balance ts = 0 := by
    rw [← evalRho e z ez ts valid, rel, e.zero]
  match ts with
  | [] => simp
  | x :: xs =>
    rw [List.map_cons, List.nodup_cons] at distinct
    have hx := fixedV x (by simp)
    have tailrel : rho (xs.map (eliminate x.v)) = 0 := by
      have h := eliminationStep z x.v (x::xs) (fun t ht => (valid t ht).2)
      rw [rel, bal, List.map_cons, rho] at h
      simp only [eliminate] at h
      apply cancel dom nz
      grind
    have dv : ((xs.map (eliminate x.v)).map Term.v).Nodup := by
      rw [List.map_map]
      exact distinct.2
    have fg : ∀ t ∈ xs.map (eliminate x.v), Term.valid e z t := by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      have mem : u ∈ x::xs := List.mem_cons_of_mem _ hu
      obtain ⟨hc,hi⟩ := valid u mem
      refine ⟨?_,hi⟩
      simp only [eliminate, e.mul, e.sub, fixedV u mem, hx, hc]
    have fv : ∀ t ∈ xs.map (eliminate x.v), e.at0 t.v = t.v := by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact fixedV u (List.mem_cons_of_mem _ hu)
    have ih := reciprocalIndependent dom e z ez nz _ dv fg fv tailrel
    have tail : ∀ t ∈ xs, t.c = 0 := by
      intro t ht
      have ne : t.v - x.v ≠ 0 := by
        intro h
        apply distinct.1
        exact List.mem_map.mpr ⟨t,ht,by grind⟩
      exact cancel dom ne (ih (eliminate x.v t) (List.mem_map.mpr ⟨t,ht,rfl⟩))
    have tb : balance xs = 0 := by
      suffices ∀ l : List (Term R), (∀ t ∈ l, t.c = 0) → balance l = 0 from this xs tail
      intro l
      induction l with
      | nil => intros; rfl
      | cons u us ih' =>
        intro hu
        rw [balance, hu u (by simp), ih' (fun t ht => hu t (List.mem_cons_of_mem _ ht))]
        grind
    rw [balance, tb] at bal
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · grind
    · exact tail t h
termination_by ts.length
decreasing_by simp

end UnitDistance
