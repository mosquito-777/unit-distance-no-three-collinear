import UnitDistance.Specialize

/-! A rational expression is represented by two polynomials. We need no
evaluation homomorphism on the entire formal power series ring: we only
transfer regular expressions with a finite presentation. -/
noncomputable section
namespace UnitDistance.Model.Spec
open Filter Polynomial
open scoped ComplexConjugate


abbrev FF := R → R → R
abbrev CC := Param → ℂ

def Link (f : FF) (g : CC) : Prop :=
  ∃ p q : Poly4, (∀ s t, form s t q ≠ 0) ∧ (∀ s t, form s t p = f s t * form s t q) ∧
    ∀ᶠ u in generic, test u p = g u * test u q

namespace Link

variable {f h : FF} {g k : CC}

theorem poly (p : Poly4) (a : ∀ s t, form s t p = f s t) (b : ∀ u, test u p = g u) :
    Link f g :=
  ⟨p,1,(by simp),fun s t => by rw [a,map_one,mul_one],
   Eventually.of_forall fun u => by rw [b,map_one,mul_one]⟩

theorem add (a : Link f g) (b : Link h k) : Link (f+h) (g+k) := by
  obtain ⟨p,q,nq,eq,aq⟩ := a
  obtain ⟨m,n,nn,en,an⟩ := b
  refine ⟨p*n+m*q,q*n,(fun s t => by rw [map_mul]; exact mul_ne_zero (nq s t) (nn s t)),?_,?_⟩
  · intro s t
    simp only [map_add,map_mul,eq,en,Pi.add_apply]
    ring
  · filter_upwards [aq,an] with u hu hv
    simp only [map_add,map_mul,hu,hv,Pi.add_apply]
    ring

theorem mul (a : Link f g) (b : Link h k) : Link (f*h) (g*k) := by
  obtain ⟨p,q,nq,eq,aq⟩ := a
  obtain ⟨m,n,nn,en,an⟩ := b
  refine ⟨p*m,q*n,(fun s t => by rw [map_mul]; exact mul_ne_zero (nq s t) (nn s t)),?_,?_⟩
  · intro s t
    simp only [map_mul,eq,en,Pi.mul_apply]
    ring
  · filter_upwards [aq,an] with u hu hv
    simp only [map_mul,hu,hv,Pi.mul_apply]
    ring

theorem neg (a : Link f g) : Link (-f) (-g) := by
  have n : Link (fun _ _ => -1) (fun _ => -1) := by
    apply poly (C (C (C (C (-1 : ℤ)))))
    · intro s t
      rw [form, ev_apply (A:=Poly2[X]),eval₂_C,ev_apply (A:=Poly2),eval₂_C]
      change (Polynomial.map liftZ (C (C (-1 : ℤ))) : K[X]).toPowerSeries = _
      rw [Polynomial.map_C,Polynomial.coe_C]
      simp
    · intro u
      simp [test,four,ev_apply]
  convert n.mul a using 1
  · funext s t; simp
  · funext u; simp

theorem sub (a : Link f g) (b : Link h k) : Link (f-h) (g-k) := by
  rw [sub_eq_add_neg, sub_eq_add_neg g k]
  exact a.add b.neg

theorem unit (a : Link f g) (e : ∀ s t, f s t * h s t = 1) : Link h (fun u => (g u)⁻¹) := by
  obtain ⟨p,q,nq,eq,aq⟩ := a
  have hp (s t) : form s t p ≠ 0 := by
    rw [eq]
    exact mul_ne_zero (left_ne_zero_of_mul (show f s t * h s t ≠ 0 by rw [e]; exact one_ne_zero)) (nq s t)
  have np : p ≠ 0 := fun h0 => hp 0 0 (by rw [h0,map_zero])
  refine ⟨q,p,hp,?_,?_⟩
  · intro s t
    rw [eq,← mul_assoc,mul_comm (h s t),e,one_mul]
  · filter_upwards [aq,avoid np] with u hu hn
    have nz : g u ≠ 0 := left_ne_zero_of_mul (hu ▸ hn : g u * test u q ≠ 0)
    rw [hu,inv_mul_cancel_left₀ nz]

theorem zero_iff (a : Link f g) : ∀ᶠ u in generic, g u = 0 ↔ ∀ s t, f s t = 0 := by
  obtain ⟨p,q,nq,eq,aq⟩ := a
  have nqo : q ≠ 0 := fun h0 => nq 0 0 (by rw [h0,map_zero])
  by_cases hz : ∀ s t, f s t = 0
  · have hp := form_sep p (fun s t => by rw [eq,hz,zero_mul])
    filter_upwards [aq, avoid nqo] with u hu hn
    rw [hp,map_zero] at hu
    exact iff_of_true ((mul_eq_zero.mp hu.symm).resolve_right hn) hz
  · have hp : p ≠ 0 := by
      intro h0
      apply hz
      intro s t
      have hh := eq s t
      rw [h0,map_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_right (nq s t)
    filter_upwards [aq,avoid hp] with u hu hn
    exact iff_of_false (fun h => hn (by rw [hu,h,zero_mul])) hz

end Link
end UnitDistance.Model.Spec
