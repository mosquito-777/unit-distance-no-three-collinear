import UnitDistance.Cosets

/-! Simple and double diagonal roots and the first-order identity at a pole. -/
noncomputable section
namespace UnitDistance.Cleared
open Polynomial
variable {I F : Type} [CommRing F] [Fintype I] [DecidableEq I]

theorem sum_linear (x : I → F) (f : Rep I F) (s : F) (hb : f.base = 0)
    (ha : ∀ i, (f.row i).a = 0) :
    ∃ b c, ∀ t, num x f s t = (t-s)^2 * (b + (t-s)*c) := by
  refine ⟨∑ p, omitFactor x p s * (f.row p).b, ∑ p, omitFactor x p s * (f.row p).c,?_⟩
  intro t
  simp only [num,hb,mul_zero,zero_add,Quad.val,ha,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _;ring

def residual (x : I → F) (f : Rep I F) (p : I) (t : F) :=
  omitFactor x p t * f.base - ∑ i, omitFactor x i t * (f.row i).val (x p-t)

theorem residual_factor (x : I → F) (f : Rep I F) (p : I) (t : F) :
    num x f t (x p) = (t-x p)*residual x f p t := by
  rw [num,← factor x p,residual];ring

theorem residual_at (x : I → F) (f : Rep I F) (p : I) :
    residual x f p (x p) = omitFactor x p (x p) * (f.base - (f.row p).a) := by
  rw [residual,Finset.sum_eq_single p]
  · simp [Quad.val,mul_sub]
  · intro j _ hj
    have z : omitFactor x j (x p) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm,Finset.mem_univ p⟩)
      exact sub_self _
    rw [z,zero_mul]
  · simp

variable [IsDomain F] {x : I → F} {f g : Rep I F}

theorem diagonal_counts [Infinite F] (hx : Function.Injective x) (h : Swapped x f g) (p : I) :
    f.base * (g.row p).a - g.base * (f.row p).a = 0 := by
  let y := liftPos x
  let u := liftRep f
  let v := liftRep g
  have e : num y u (y p) X * num y v X (y p) -
      num y v (y p) X * num y u X (y p) = 0 := by
    apply Polynomial.funext
    intro t
    simp only [y,u,v,eval_sub,eval_mul,num_eval,eval_zero,eval_X]
    simpa only [liftPos,eval_C] using h (x p) t
  rw [at_pole,at_pole,residual_factor,residual_factor] at e
  have hn : X-y p ≠ 0 := sub_ne_zero.mpr (X_ne_C _)
  have hn' := omit_ne (lift_inj hx) p
  have k : (u.row p).val (X-y p) * residual y v p X -
      (v.row p).val (X-y p) * residual y u p X = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hn hn') hn)
    rw [mul_zero]
    change (X-y p) * omitFactor y p (y p) * (X-y p) * _ = 0
    linear_combination e
  have val (j : Rep I F) : eval (x p) (residual y (liftRep j) p X) = residual x j p (x p) := by
    simp only [residual,y,liftPos,liftRep,omitFactor,Quad.val,eval_mul,eval_sub,eval_add,
      eval_prod,eval_finset_sum,eval_X,eval_C]
  have a := congrArg (eval (x p)) k
  unfold u v at a
  rw [eval_sub,eval_mul,eval_mul,val,val,eval_zero,residual_at,residual_at] at a
  simp only [Quad.val,eval_add,eval_mul,eval_sub,eval_X,y,liftPos,liftRep,eval_C,
    sub_self,zero_mul,add_zero] at a
  apply mul_left_cancel₀ (omit_ne hx p)
  rw [mul_zero]
  linear_combination -a

variable [CharZero F]

theorem two_roots_double (hx : Function.Injective x) (hb : f.base = 0)
    (ha : ∀ i, (f.row i).a = 0) {p q : I} (ne : p ≠ q)
    (hp : Root x f p) (hq : Root x f q) : ∀ i, Dead (f.row i) := by
  obtain ⟨b,c,H⟩ := sum_linear (liftPos x) (liftRep f) X
    (by simp [liftRep,hb]) (by intro j; simp [liftRep,ha])
  have van (i : I) (hi : Root x f i) : b+(C (x i)-X)*c = 0 := by
    unfold Root at hi
    rw [H] at hi
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm (X_ne_C _))))
  have hc : c = 0 := by
    have eq : (C (x p)-C (x q))*c = 0 := by linear_combination van p hp - van q hq
    exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (C_injective.ne (hx.ne ne)))
  have hz : b = 0 := by simpa [hc] using van p hp
  intro j
  apply detect hx
  intro t
  have h : num (liftPos x) (liftRep f) X (C t) = 0 := by rw [H];simp [hc,hz]
  simpa only [num_eval,eval_C,eval_X,eval_zero] using congrArg (eval (x j)) h

theorem root_counts (hx : Function.Injective x) (nz : ¬ ∀ i, Dead (f.row i))
    (s : Finset I) (hs : ∀ p ∈ s, Root x f p) :
    s.card ≤ 3 ∧ (f.base = 0 → s.card ≤ 2) ∧
      (f.base = 0 → (∀ i, (f.row i).a = 0) → s.card ≤ 1) := by
  have two (hb : f.base = 0) : s.card ≤ 2 := by
    by_contra! hn
    obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := Finset.two_lt_card_iff.mp hn
    exact nz (root_bound hx hb pq pr qr (hs p hp) (hs q hq) (hs r hr))
  refine ⟨?_,two,?_⟩
  · by_cases hb : f.base = 0
    · exact (two hb).trans (by decide)
    by_contra! hn
    obtain ⟨p,q,r,t,hp,hq,hr,ht,pq,pr,pt,qr,qt,rt⟩ := Finset.three_lt_card_iff.mp hn
    exact no_four_roots hx hb pq pr pt qr qt rt (hs p hp) (hs q hq) (hs r hr) (hs t ht)
  · intro hb ha
    by_contra! hn
    obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp hn
    exact nz (two_roots_double hx hb ha pq (hs p hp) (hs q hq))

end UnitDistance.Cleared
