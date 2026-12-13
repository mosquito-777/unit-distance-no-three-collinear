import UnitDistance.Numerator

/-!
A root bound without multiplicity bookkeeping. When the projected constant
term vanishes, the diagonal factor can be removed. Three more roots then
annihilate the remaining quadratic. We retain the independent variable as X
in a polynomial ring, so cancellation never discards exceptional values.
-/
noncomputable section
namespace UnitDistance.Cleared
open Polynomial

variable {F I : Type} [CommRing F]

theorem divided (q : Quad F) (u v : F) :
    q.val u - q.val v = (u-v) * (q.b + (u+v)*q.c) := by
  unfold Quad.val
  ring

theorem three [IsDomain F] (q : Quad F) {u v w : F}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : q.val u = 0) (hv : q.val v = 0) (hw : q.val w = 0) :
    q.a = 0 ∧ q.b = 0 ∧ q.c = 0 := by
  have step (y : F) (hy : u ≠ y) (e : q.val y = 0) : q.b + (u+y)*q.c = 0 := by
    have H := divided q u y
    rw [hu, e, sub_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (sub_ne_zero.mpr hy)
  have h1 := step v huv hv
  have h2 := step w huw hw
  have h3 : (v-w) * q.c = 0 := by
    rw [show (v-w) * q.c = (q.b + (u+v)*q.c) - (q.b + (u+w)*q.c) by ring, h1, h2, sub_zero]
  have hc := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hvw)
  have hb : q.b = 0 := by simpa [hc] using h1
  exact ⟨by simpa [Quad.val, hb, hc] using hu, hb, hc⟩

def Dead (q : Quad F) := q.a = 0 ∧ q.b = 0 ∧ q.c = 0

theorem Dead.zero {q : Quad F} (h : Dead q) (d : F) : q.val d = 0 := by
  simp [Quad.val, h.1, h.2.1, h.2.2]

def liftRep (f : Rep I F) : Rep I F[X] :=
  ⟨C f.base, fun p => ⟨C (f.row p).a, C (f.row p).b, C (f.row p).c⟩⟩

def liftPos (x : I → F) (p : I) : F[X] := C (x p)

theorem lift_inj {x : I → F} (hx : Function.Injective x) : Function.Injective (liftPos x) :=
  fun _ _ h => hx (C_injective h)

variable [Fintype I] [DecidableEq I]

theorem num_eval (x : I → F) (f : Rep I F) (s t : F[X]) (u : F) :
    eval u (num (liftPos x) (liftRep f) s t) = num x f (eval u s) (eval u t) := by
  simp only [num, liftRep, liftPos, Quad.val, den, omitFactor, eval_add, eval_mul, eval_prod,
    eval_sub, eval_finset_sum, eval_C]

theorem sum_quad (x : I → F) (f : Rep I F) (s : F) :
    ∃ Q : Quad F, ∀ t, num x f s t = den x s * f.base + (t-s) * Q.val (t-s) := by
  refine ⟨⟨∑ p, omitFactor x p s * (f.row p).a, ∑ p, omitFactor x p s * (f.row p).b,
    ∑ p, omitFactor x p s * (f.row p).c⟩, ?_⟩
  intro t
  simp only [num, Quad.val, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

variable [IsDomain F]

theorem detect [CharZero F] {x : I → F} (hx : Function.Injective x)
    (f : Rep I F) (p : I) (h : ∀ t, num x f (x p) t = 0) : Dead (f.row p) := by
  have H (d : F) (hd : d ≠ 0) : (f.row p).val d = 0 := by
    have e := h (d + x p)
    rw [at_pole, add_sub_cancel_right] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hd (omit_ne hx p))
  exact three (f.row p) (u:=1) (v:=2) (w:=3) (by norm_num) (by norm_num) (by norm_num)
    (H _ one_ne_zero) (H _ (by norm_num)) (H _ (by norm_num))

def Root (x : I → F) (f : Rep I F) (p : I) : Prop :=
  num (liftPos x) (liftRep f) X (C (x p)) = 0

theorem one_root [CharZero F] [Infinite F] {x : I → F} (hx : Function.Injective x)
    {f g : Rep I F} (h : Swapped x f g) {p : I}
    (hf : ¬ Dead (f.row p)) (hg : Dead (g.row p)) : Root x g p := by
  have hn : num (liftPos x) (liftRep f) (C (x p)) X ≠ 0 := by
    intro e
    apply hf
    apply detect hx
    intro t
    have hh := congrArg (eval t) e
    simpa only [num_eval, eval_X, eval_C, eval_zero] using hh
  unfold Root
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  apply Polynomial.funext
  intro t
  rw [eval_mul, num_eval, num_eval, eval_X, eval_C, eval_zero]
  have z : num x g (x p) t = 0 := by rw [at_pole, hg.zero, mul_zero]
  simpa only [z, zero_mul, sub_zero] using h (x p) t

theorem root_bound [CharZero F] {x : I → F} (hx : Function.Injective x)
    {g : Rep I F} (hb : g.base = 0)
    {p q r : I} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : Root x g p) (hq : Root x g q) (hr : Root x g r) :
    ∀ j, Dead (g.row j) := by
  obtain ⟨Q,H⟩ := sum_quad (liftPos x) (liftRep g) X
  have van (i : I) (hi : Root x g i) : Q.val (C (x i) - X) = 0 := by
    unfold Root at hi
    rw [H, show (liftRep g).base = 0 by simp [liftRep,hb], mul_zero, zero_add] at hi
    exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr (Ne.symm (X_ne_C _)))
  have hi : Function.Injective (fun i => C (x i) - X : I → F[X]) :=
    fun i j h => hx (C_injective (sub_left_inj.mp h))
  have dead : Dead Q := three Q (hi.ne hpq) (hi.ne hpr) (hi.ne hqr)
    (van p hp) (van q hq) (van r hr)
  intro j
  apply detect hx
  intro t
  have h : num (liftPos x) (liftRep g) X (C t) = 0 := by
    rw [H, dead.zero, show (liftRep g).base = 0 by simp [liftRep,hb]]
    simp
  simpa only [num_eval, eval_C, eval_X, eval_zero] using congrArg (eval (x j)) h

end UnitDistance.Cleared
