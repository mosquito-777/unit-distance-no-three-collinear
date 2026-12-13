import UnitDistance.Product
import Mathlib.Data.Complex.Basic
import Mathlib.Order.Filter.Cofinite

/-! Separation by two families of evaluations of ℤ[Z,z,s,t].
The first evaluates in the local ring. The second uses integer Z,z,x,y
and s=x+iy, t=x-iy. All finite lists of nonvanishing tests can be
enforced at once by multiplication. -/
noncomputable section
namespace UnitDistance.Model.Spec
open Polynomial Filter

abbrev Poly2 := ℤ[X][X]
abbrev Poly4 := Poly2[X][X]

def base : Poly2 →+* R :=
  (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom liftZ)

theorem base_inj : Function.Injective base :=
  (Polynomial.coe_injective K).comp (Polynomial.map_injective liftZ liftZ_inj)

def form (s t : R) : Poly4 →+* R := eval₂RingHom (eval₂RingHom base s) t

theorem ev_apply {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (b : B) (p : A[X]) :
    eval₂RingHom f b p = eval₂ f b p := rfl

theorem split_coeff {A B : Type} [CommRing A] [CommRing B] [IsDomain B] [CharZero B]
    (f : A →+* B) (p : A[X]) (h : ∀ n : ℕ, eval₂RingHom f (n:B) p = 0) (k : ℕ) :
    f (p.coeff k) = 0 := by
  have he : p.map f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=B))).mono
    rintro _ ⟨n,rfl⟩
    change eval (n:B) (p.map f) = 0
    rw [← eval₂_eq_eval_map]
    exact h n
  rw [← coeff_map, he, coeff_zero]

theorem form_sep (p : Poly4) (h : ∀ s t, form s t p = 0) : p = 0 := by
  apply Polynomial.ext; intro i
  apply Polynomial.ext; intro j
  have hi (s : R) := split_coeff (A:=Poly2[X]) (B:=R) (eval₂RingHom base s) p (fun n => h s n) i
  have hj := split_coeff (A:=Poly2) (B:=R) base (p.coeff i) (fun n => hi n) j
  exact base_inj (by simpa only [coeff_zero,map_zero] using hj)

def four {B : Type} [CommRing B] (a b s t : B) : Poly4 →+* B :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (eval₂RingHom (Int.castRingHom B) a) b) s) t

theorem ev_hom {A B C' : Type} [CommRing A] [CommRing B] [CommRing C']
    (g : B →+* C') (f : A →+* B) (x : B) :
    g.comp (eval₂RingHom f x) = eval₂RingHom (g.comp f) (g x) := by
  apply RingHom.ext; intro p
  exact hom_eval₂ p f g x

theorem four_map {B B' : Type} [CommRing B] [CommRing B'] (g : B →+* B')
    (a b s t : B) (p : Poly4) :
    g (four a b s t p) = four (g a) (g b) (g s) (g t) p := by
  change (g.comp (four a b s t)) p = _
  erw [four, ev_hom (A:=Poly2[X]) g, ev_hom (A:=Poly2) g, ev_hom (A:=ℤ[X]) g, ev_hom (A:=ℤ) g,
    RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B'), four]

theorem extend (p : Poly4) (a b s t : ℂ[X])
    (h : ∀ n : ℕ, four (eval (n:ℂ) a) (eval (n:ℂ) b)
      (eval (n:ℂ) s) (eval (n:ℂ) t) p = 0) (u : ℂ) :
    four (eval u a) (eval u b) (eval u s) (eval u t) p = 0 := by
  have he : four a b s t p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℂ))).mono
    rintro _ ⟨n,rfl⟩
    change evalRingHom (n:ℂ) (four a b s t p) = 0
    rw [four_map]
    exact h n
  change four (evalRingHom u a) (evalRingHom u b) (evalRingHom u s) (evalRingHom u t) p = 0
  rw [← four_map,he,map_zero]

structure Param where
  A : ℕ
  B : ℕ
  x : ℕ
  y : ℕ

def test (u : Param) : Poly4 →+* ℂ :=
  four (u.A:ℂ) u.B ((u.x:ℂ) + Complex.I * u.y) ((u.x:ℂ) - Complex.I * u.y)

theorem test_sep (p : Poly4) (h : ∀ u, test u p = 0) : p = 0 := by
  have h1 (a b y : ℕ) (x : ℂ) :
      four (a:ℂ) b (x + Complex.I*y) (x - Complex.I*y) p = 0 := by
    have H := extend p (C (a:ℂ)) (C (b:ℂ)) (X + C (Complex.I*y))
      (X - C (Complex.I*y)) (by
        intro n
        simp only [eval_C,eval_add,eval_sub,eval_X]
        exact h ⟨a,b,n,y⟩) x
    simpa only [eval_C,eval_X,eval_add,eval_sub] using H
  have h2 (a b : ℕ) (x y : ℂ) :
      four (a:ℂ) b (x + Complex.I*y) (x - Complex.I*y) p = 0 := by
    have H := extend p (C (a:ℂ)) (C (b:ℂ)) (C x + C Complex.I * X)
      (C x - C Complex.I * X) (by
        intro n
        simp only [eval_C,eval_add,eval_sub,eval_mul,eval_X]
        exact h1 a b n x) y
    simpa only [eval_C,eval_X,eval_add,eval_sub,eval_mul] using H
  have h3 (a b s t : ℕ) : four (a:ℂ) b s t p = 0 := by
    have H := h2 a b (((s:ℂ)+t)/2) (((s:ℂ)-t)/2/Complex.I)
    rw [mul_div_cancel₀ _ Complex.I_ne_zero,
      show ((s:ℂ)+t)/2 + (s-t)/2 = s by ring,
      show ((s:ℂ)+t)/2 - (s-t)/2 = t by ring] at H
    exact H
  let f := Int.castRingHom ℂ
  let g (a : ℕ) := eval₂RingHom f (a:ℂ)
  let k (a b : ℕ) := eval₂RingHom (g a) (b:ℂ)
  ext i j m n
  have step1 (a b s : ℕ) := split_coeff (A:=Poly2[X]) (B:=ℂ) (eval₂RingHom (k a b) (s:ℂ)) p (h3 a b s) i
  have step2 (a b : ℕ) := split_coeff (A:=Poly2) (B:=ℂ) (k a b) (p.coeff i) (step1 a b) j
  have step3 (a : ℕ) := split_coeff (A:=ℤ[X]) (B:=ℂ) (g a) _ (step2 a) m
  have step4 := split_coeff (A:=ℤ) (B:=ℂ) f _ step3 n
  simpa [f] using step4

/-- A set is large if it contains the complement of a polynomial zero set. -/
def generic : Filter Param where
  sets := {U | ∃ p : Poly4, p ≠ 0 ∧ ∀ u, test u p ≠ 0 → u ∈ U}
  univ_sets := ⟨1,one_ne_zero, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro U V ⟨p,hp,h⟩ e
    exact ⟨p,hp,fun u hu => e (h u hu)⟩
  inter_sets := by
    rintro U V ⟨p,hp,h⟩ ⟨q,hq,g⟩
    refine ⟨p*q, mul_ne_zero hp hq, ?_⟩
    intro u e
    rw [map_mul] at e
    exact ⟨h u (left_ne_zero_of_mul e),g u (right_ne_zero_of_mul e)⟩

instance generic_nonempty : generic.NeBot := by
  constructor
  intro h
  have hh : (∅ : Set Param) ∈ generic := by rw [h]; trivial
  obtain ⟨p,hp,he⟩ := hh
  exact hp (test_sep p fun u => Classical.byContradiction fun hn => he u hn)

theorem avoid {p : Poly4} (h : p ≠ 0) : ∀ᶠ u in generic, test u p ≠ 0 :=
  ⟨p,h,fun _ hu => hu⟩

end UnitDistance.Model.Spec
