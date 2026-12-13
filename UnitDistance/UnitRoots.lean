import UnitDistance.Main

/-! The converse to the unit-length identity, before specialization. -/
noncomputable section
namespace UnitDistance.Cleared
open Polynomial
variable {F I : Type} [CommRing F] [IsDomain F]

theorem four (A : F) (q : Quad F) {u v w y : F}
    (uv : u ≠ v) (uw : u ≠ w) (uy : u ≠ y) (vw : v ≠ w) (vy : v ≠ y) (wy : w ≠ y)
    (hu : A + u*q.val u = 0) (hv : A + v*q.val v = 0)
    (hw : A + w*q.val w = 0) (hy : A + y*q.val y = 0) : A = 0 := by
  let d : Quad F := ⟨q.val u,q.b+u*q.c,q.c⟩
  have h (t : F) (ne : u ≠ t) (ht : A + t*q.val t = 0) : d.val t = 0 := by
    apply (mul_eq_zero.mp (show (u-t)*d.val t = 0 from ?_)).resolve_left (sub_ne_zero.mpr ne)
    dsimp [d,Quad.val] at *
    linear_combination hu - ht
  have hz : q.val u = 0 := (three d vw vy wy (h v uv hv) (h w uw hw) (h y uy hy)).1
  simpa [hz] using hu

variable [Fintype I] [DecidableEq I]

theorem no_four_roots {x : I → F} (hx : Function.Injective x) {f : Rep I F}
    (hb : f.base ≠ 0) {p q r s : I}
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    (hp : Root x f p) (hq : Root x f q) (hr : Root x f r) (hs : Root x f s) : False := by
  obtain ⟨Q,h⟩ := sum_quad (liftPos x) (liftRep f) X
  have hi : Function.Injective (fun i => C (x i) - X : I → F[X]) :=
    fun i j e => hx (C_injective (sub_left_inj.mp e))
  unfold Root at hp hq hr hs
  rw [h] at hp hq hr hs
  have e := four _ Q (hi.ne pq) (hi.ne pr) (hi.ne ps) (hi.ne qr) (hi.ne qs) (hi.ne rs)
    hp hq hr hs
  have hn : den (liftPos x) X ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => sub_ne_zero.mpr (X_ne_C _)
  exact mul_ne_zero hn (show (liftRep f).base ≠ 0 by simp [liftRep,hb]) e

theorem unit_root [CharZero F] [Infinite F] {x : I → F} (hx : Function.Injective x)
    {f : Rep I F} {p : I} (hf : ¬ Dead (f.row p))
    (h : ∀ t, num x f (x p) t * num x f t (x p) = 0) : Root x f p := by
  have hn : num (liftPos x) (liftRep f) (C (x p)) X ≠ 0 := by
    intro e
    apply hf
    apply detect hx
    intro t
    simpa only [num_eval, eval_X, eval_C, eval_zero] using congrArg (eval t) e
  unfold Root
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  apply Polynomial.funext
  intro t
  rw [eval_mul,num_eval,num_eval,eval_X,eval_C,eval_zero]
  exact h t

end UnitDistance.Cleared

namespace UnitDistance.Model.Spec
open Cleared
variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I]
def UnitIdentity (G : Grid r I) (a b : Vertex r I) : Prop :=
  ∀ s t, (layout G).edge a b s t * (layout G).edge a b t s = normal G s t * normal G t s

namespace UnitIdentity
variable {G : Grid r I} {a b : Vertex r I} (h : UnitIdentity G a b)
include h

theorem sign : (layout G).T b - (layout G).T a = 1 ∨ (layout G).T b - (layout G).T a = -1 := by
  obtain ⟨s,hs⟩ := not_forall.mp (normal_ne G)
  obtain ⟨t,ht⟩ := not_forall.mp hs
  let v := (layout G).T b - (layout G).T a
  have ed : (layout G).edge a b s s = normal G s t * ι v := by
    change num G.x _ s s = _
    simp only [num, sub_self, zero_mul, add_zero, Grid.rep, Scheme.delta, normal, v]
    ring
  have hh := h s s
  rw [ed] at hh
  have e : (v-1)*(v+1) = 0 := by
    apply (show Function.Injective ι from PowerSeries.C_injective)
    rw [map_mul,map_sub,map_add,map_one,map_zero]
    apply mul_left_cancel₀ (mul_ne_zero ht ht)
    change normal G s t * ι v * (normal G s t * ι v) = normal G s t * normal G s t at hh
    linear_combination hh
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

theorem total_ne : (layout G).T b ≠ (layout G).T a := by
  intro e
  have a1 := h.sign
  rw [e,sub_self] at a1
  simp at a1

theorem root {p : I} (hp : b p ≠ a p) :
    Root G.x (G.rep ((layout G).delta a b)) p := by
  letI : Infinite R := Infinite.of_injective (fun n : ℕ => (n : R)) Nat.cast_injective
  apply unit_root G.inj
  · intro ed
    exact hp (((layout G).X_zero a b p).mp ((jet_dead _ _ _ _).mp ed).2.1)
  intro t
  have hn : normal G (G.x p) t = 0 := by
    rw [normal,← factor G.x p,sub_self,zero_mul,mul_zero]
  exact (h (G.x p) t).trans (by rw [hn,zero_mul])

theorem one_per_layer (same : Same G a b) :
    ∃ p : Layer → I, (∀ i, G.layer (p i) = i) ∧ (∀ i, b (p i) ≠ a (p i)) ∧
      ∀ q, b q ≠ a q → q = p (G.layer q) := by
  have ex (i : Layer) : ∃ q, G.layer q = i ∧ b q ≠ a q := by
    by_contra! no
    exact h.total_ne (Balanced.total same (i:=i) no)
  choose p ep hp using ex
  refine ⟨p,ep,hp,?_⟩
  intro q hq
  by_contra ne
  have nq (i) : q ≠ p i := fun he => ne (by rw [he,ep])
  have inj : Function.Injective p := Function.LeftInverse.injective (g:=G.layer) ep
  have hb : (G.rep ((layout G).delta a b)).base ≠ 0 := by
    have hz := sub_ne_zero.mpr h.total_ne
    have hin : ι ((layout G).T b - (layout G).T a) ≠ 0 :=
      fun e => hz (PowerSeries.C_injective (e.trans (map_zero ι).symm))
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 z_ne)) hin
  exact no_four_roots G.inj hb (nq .first) (nq .second) (nq .third)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (h.root hq) (h.root (hp _)) (h.root (hp _)) (h.root (hp _))

end UnitIdentity
end UnitDistance.Model.Spec
