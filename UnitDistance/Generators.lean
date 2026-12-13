import UnitDistance.Rational

noncomputable section
namespace UnitDistance.Model.Spec
open Polynomial Filter
open scoped ComplexConjugate

theorem Ready.left : Ready (fun s _ => s) := by
  let g : CC := fun u => (u.x:ℂ) + Complex.I*u.y
  refine ⟨g, ?_, ?_, ?_⟩
  · apply Link.poly (C (X : Poly2[X]))
    · intro s t
      rw [form,ev_apply (A:=Poly2[X]),eval₂_C,ev_apply (A:=Poly2),eval₂_X]
    · intro u; simp [test,four,ev_apply,g]
  · apply Link.poly X
    · intro s t
      rw [form,ev_apply (A:=Poly2[X]),eval₂_X]; rfl
    · intro u; simp [test,four,Bar,g,sub_eq_add_neg]
  · intro u
    exact ⟨u.x,u.y,by simp [coord,g]⟩

theorem Ready.rev {f : FF} (a : Ready f) : Ready (Rev f) := by
  obtain ⟨g,h⟩ := a
  refine ⟨Bar g,h.rev,?_,fun u => (h.rat u).conjugate⟩
  unfold Rev Bar
  simp only [starRingEnd_self_apply]
  exact h.main

theorem Ready.right : Ready (fun _ t => t) := Ready.left.rev

def Reg (x : R) := Ready (fun _ _ => x)
def Const (x : K) := Reg (ι x)

theorem reg_test (x : R) (q : Poly2) (hq : base q = x)
    (f : Param → ℕ) (he : ∀ u, test u (C (C q)) = (f u:ℂ)) : Reg x := by
  have h : Link (fun _ _ => x) (fun u => (f u:ℂ)) := by
    apply Link.poly (C (C q)) _ he
    intro s t
    rw [form,ev_apply (A:=Poly2[X]),eval₂_C,ev_apply (A:=Poly2),eval₂_C,hq]
  refine ⟨fun u => (f u:ℂ), h, ?_, fun _ => Gaussian.nat _⟩
  unfold Rev Bar
  simp only [map_natCast]; exact h

theorem reg_z : Reg z := by
  apply reg_test z X _ Param.B
  · intro u; simp [test,four,ev_apply]
  · change (Polynomial.map liftZ X : K[X]).toPowerSeries = z
    rw [Polynomial.map_X,Polynomial.coe_X]; rfl

theorem const_Z : Const Z := by
  apply reg_test (ι Z) (C X) _ Param.A
  · intro u; simp [test,four,ev_apply]
  · change (Polynomial.map liftZ (C X) : K[X]).toPowerSeries = _
    rw [Polynomial.map_C,Polynomial.coe_C,liftZ_X]; rfl

namespace Reg
variable {a b : R}
theorem zero : Reg 0 := Ready.zero
theorem one : Reg 1 := Ready.one
theorem add (ha : Reg a) (hb : Reg b) : Reg (a+b) := Ready.add ha hb
theorem sub (ha : Reg a) (hb : Reg b) : Reg (a-b) := Ready.sub ha hb
theorem mul (ha : Reg a) (hb : Reg b) : Reg (a*b) := Ready.mul ha hb
theorem unit (ha : Reg a) (he : a*b = 1) : Reg b := Ready.unit ha (fun _ _ => he)
theorem neg (ha : Reg a) : Reg (-a) := by simpa using zero.sub ha
theorem pow (ha : Reg a) (n : ℕ) : Reg (a^n) := Ready.pow ha _
theorem nat (n : ℕ) : Reg (n:R) := Ready.nat n
theorem sum {J : Type} (d : Finset J) (f : J → R) (hf : ∀ j, Reg (f j)) :
    Reg (∑ j ∈ d, f j) := Ready.sum d (fun j _ _ => f j) hf
end Reg

namespace Const
variable {a b : K}
theorem zero : Const 0 := by rw [Const,map_zero]; exact Reg.zero
theorem one : Const 1 := by rw [Const,map_one]; exact Reg.one
theorem add (ha : Const a) (hb : Const b) : Const (a+b) := by
  rw [Const,map_add]; exact Reg.add ha hb
theorem sub (ha : Const a) (hb : Const b) : Const (a-b) := by
  rw [Const,map_sub]; exact Reg.sub ha hb
theorem mul (ha : Const a) (hb : Const b) : Const (a*b) := by
  rw [Const,map_mul]; exact Reg.mul ha hb
theorem pow (ha : Const a) (n : ℕ) : Const (a^n) := by
  rw [Const,map_pow]; exact Reg.pow ha _
theorem nat (n : ℕ) : Const (n:K) := by rw [Const,map_natCast]; exact Reg.nat n
theorem inv (ha : Const a) (hn : a ≠ 0) : Const (a⁻¹) :=
  Reg.unit ha (by rw [← map_mul, mul_inv_cancel₀ hn,map_one])
theorem div (ha : Const a) (hb : Const b) (hn : b ≠ 0) : Const (a/b) := by
  rw [div_eq_mul_inv]; exact ha.mul (hb.inv hn)
theorem sum {J : Type} (d : Finset J) (f : J → K) (hf : ∀ j, Const (f j)) :
    Const (∑ j ∈ d, f j) := by
  rw [Const,map_sum]
  exact Reg.sum d (fun j => ι (f j)) hf
theorem bit_val (b : Bool) : Const (bit b) := by cases b; exact zero; exact one
theorem two : Const 2 := by simpa using nat 2

variable {L : Type}
theorem u (A : Labels L) (k : L) : Const (A.u k) :=
  (const_Z.pow _).div (const_Z.pow _) (Z_indeterminate.powerNe _)
theorem w (A : Labels L) (k : L) : Const (A.w k) := by
  rw [Labels.w_eq]; exact ((u A k).pow _).add (two.mul ((u A k).inv (A.u_ne k)))
theorem sx [Fintype L] (A : Labels L) (a : L → Bool) : Const (A.sx a) := by
  rw [Labels.sx_sum]; exact sum _ _ fun k => (bit_val _).mul (u A k)
theorem sy [Fintype L] (A : Labels L) (a : L → Bool) : Const (A.sy a) := by
  rw [Labels.sy_sum]; exact sum _ _ fun k => (bit_val _).mul (w A k)
theorem mass_val [Fintype L] (D : Tags r L) (a : L → Bool) (i : Layer) :
    Const (mass D a i) := by
  unfold mass
  apply sum
  intro j
  split
  · exact bit_val _
  · exact zero
end Const

variable {r : ℕ}
theorem const_v (e : Coord r) : Const (v Z e) := by
  rw [← sum_u]
  exact ((Const.u _ _).add (Const.u _ _)).add (Const.u _ _)

theorem reg_recip (e : Coord r) : Reg (recip e) :=
  (Reg.one.add (reg_z.mul (const_v e))).unit (unit_recip e)

theorem reg_pos (xs : List (Coord r)) (p : Coord r → Letter) : Reg (pos xs p) := by
  induction xs with
  | nil => exact Reg.zero
  | cons e xs ih =>
    have h : Const (weight K (p e)) := by
      cases p e
      · exact Const.zero
      · exact Const.one
      · simpa [weight] using Const.nat 3
    rw [pos, List.map_cons, List.sum_cons]
    exact ((reg_z.mul h).mul (reg_recip e)).add ih
end UnitDistance.Model.Spec
