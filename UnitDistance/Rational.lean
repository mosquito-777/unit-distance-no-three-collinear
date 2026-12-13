import UnitDistance.Transfer

/-! The Gaussian rational plane and the two simultaneous evaluations.
We represent rational pairs inside ℂ to make the conjugation calculations
literal. The final finite configuration can be read off as pairs in ℚ². -/
noncomputable section
namespace UnitDistance.Model.Spec
open Filter Polynomial
open scoped ComplexConjugate

def coord (a b : ℚ) : ℂ := (a:ℂ) + Complex.I * b
def Gaussian (x : ℂ) := ∃ a b, x = coord a b

namespace Gaussian
variable {x y : ℂ}

theorem rat (a : ℚ) : Gaussian (a:ℂ) := ⟨a,0,by simp [coord]⟩
theorem nat (a : ℕ) : Gaussian (a:ℂ) := by simpa using rat (a:ℚ)
theorem zero : Gaussian 0 := by simpa using rat 0
theorem one : Gaussian 1 := by simpa using rat 1

theorem add (a : Gaussian x) (b : Gaussian y) : Gaussian (x+y) := by
  obtain ⟨r,s,rfl⟩ := a
  obtain ⟨u,v,rfl⟩ := b
  exact ⟨r+u,s+v,by simp only [coord,Rat.cast_add];ring⟩

theorem sub (a : Gaussian x) (b : Gaussian y) : Gaussian (x-y) := by
  obtain ⟨r,s,rfl⟩ := a
  obtain ⟨u,v,rfl⟩ := b
  exact ⟨r-u,s-v,by simp only [coord,Rat.cast_sub];ring⟩

theorem mul (a : Gaussian x) (b : Gaussian y) : Gaussian (x*y) := by
  obtain ⟨r,s,rfl⟩ := a
  obtain ⟨u,v,rfl⟩ := b
  refine ⟨r*u-s*v,r*v+s*u,?_⟩
  simp only [coord,Rat.cast_sub,Rat.cast_add,Rat.cast_mul]
  linear_combination (s:ℂ) * (v:ℂ) * Complex.I_sq

theorem conjugate (a : Gaussian x) : Gaussian (conj x) := by
  obtain ⟨r,s,rfl⟩ := a
  exact ⟨r,-s,by simp [coord]⟩

theorem inv (a : Gaussian x) : Gaussian (x⁻¹) := by
  by_cases hx : x = 0
  · rw [hx,inv_zero]; exact zero
  have hn : x * conj x ≠ 0 := mul_ne_zero hx (by simpa using hx)
  have e : x⁻¹ = conj x * (x*conj x)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc, mul_inv_cancel₀ hn]
  rw [e]
  apply a.conjugate.mul
  obtain ⟨r,s,rfl⟩ := a
  have norm : coord r s * conj (coord r s) = ((r^2+s^2 : ℚ) : ℂ) := by
    simp only [coord,map_add,map_ratCast,map_mul,Complex.conj_I,Rat.cast_add,Rat.cast_pow]
    linear_combination -(s:ℂ)^2 * Complex.I_sq
  rw [norm, ← Rat.cast_inv]
  exact rat _

theorem div (a : Gaussian x) (b : Gaussian y) : Gaussian (x/y) := by
  rw [div_eq_mul_inv]
  exact a.mul b.inv

end Gaussian

def Rev (f : FF) : FF := fun s t => f t s
def Bar (g : CC) : CC := fun u => conj (g u)
structure Models (f : FF) (g : CC) : Prop where
  main : Link f g
  rev : Link (Rev f) (Bar g)
  rat : ∀ u, Gaussian (g u)

namespace Models
variable {f h : FF} {g k : CC}

theorem add (a : Models f g) (b : Models h k) : Models (f+h) (g+k) := by
  refine ⟨a.main.add b.main,?_,fun u => (a.rat u).add (b.rat u)⟩
  rw [show Bar (g+k) = Bar g + Bar k by funext u; simp [Bar]]
  exact a.rev.add b.rev

theorem sub (a : Models f g) (b : Models h k) : Models (f-h) (g-k) := by
  refine ⟨a.main.sub b.main,?_,fun u => (a.rat u).sub (b.rat u)⟩
  rw [show Bar (g-k) = Bar g - Bar k by funext u; simp [Bar]]
  exact a.rev.sub b.rev

theorem mul (a : Models f g) (b : Models h k) : Models (f*h) (g*k) := by
  refine ⟨a.main.mul b.main,?_,fun u => (a.rat u).mul (b.rat u)⟩
  rw [show Bar (g*k) = Bar g * Bar k by funext u; simp [Bar]]
  exact a.rev.mul b.rev

theorem unit (a : Models f g) (e : ∀ s t, f s t * h s t = 1) :
    Models h (fun u => (g u)⁻¹) := by
  refine ⟨a.main.unit e,?_,fun u => (a.rat u).inv⟩
  rw [show Bar (fun u => (g u)⁻¹) = (fun u => (Bar g u)⁻¹) by funext u; simp [Bar]]
  exact a.rev.unit (fun s t => e t s)

end Models

def Ready (f : FF) := ∃ g, Models f g

namespace Ready
variable {f h : FF}

theorem zero : Ready (fun _ _ => 0) := by
  have l : Link (fun _ _ => 0) (fun _ => 0) := Link.poly 0 (by simp) (by simp)
  refine ⟨fun _ => 0,l,?_,fun _ => Gaussian.zero⟩
  unfold Rev Bar
  simp only [map_zero]; exact l

theorem one : Ready (fun _ _ => 1) := by
  have l : Link (fun _ _ => 1) (fun _ => 1) := Link.poly 1 (by simp) (by simp)
  refine ⟨fun _ => 1,l,?_,fun _ => Gaussian.one⟩
  unfold Rev Bar
  simp only [map_one]; exact l

theorem add (a : Ready f) (b : Ready h) : Ready (fun s t => f s t + h s t) := by
  obtain ⟨_,ha⟩ := a; obtain ⟨_,hb⟩ := b
  exact ⟨_,ha.add hb⟩

theorem sub (a : Ready f) (b : Ready h) : Ready (fun s t => f s t - h s t) := by
  obtain ⟨_,ha⟩ := a; obtain ⟨_,hb⟩ := b
  exact ⟨_,ha.sub hb⟩

theorem mul (a : Ready f) (b : Ready h) : Ready (fun s t => f s t * h s t) := by
  obtain ⟨_,ha⟩ := a; obtain ⟨_,hb⟩ := b
  exact ⟨_,ha.mul hb⟩

theorem unit (a : Ready f) (e : ∀ s t, f s t * h s t = 1) : Ready h := by
  obtain ⟨_,ha⟩ := a
  exact ⟨_,ha.unit e⟩

theorem pow (a : Ready f) (n : ℕ) : Ready (fun s t => f s t ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul a

theorem nat (n : ℕ) : Ready (fun _ _ => (n:R)) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => simpa only [Nat.cast_succ] using ih.add one

theorem sum {I : Type} (d : Finset I) (f : I → FF) (a : ∀ i, Ready (f i)) :
    Ready (fun s t => ∑ i ∈ d, f i s t) := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using zero
  | @insert b d hb ih => simpa [Finset.sum_insert hb] using (a b).add ih

theorem prod {I : Type} (d : Finset I) (f : I → FF) (a : ∀ i, Ready (f i)) :
    Ready (fun s t => ∏ i ∈ d, f i s t) := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using one
  | @insert b d hb ih => simpa [Finset.prod_insert hb] using (a b).mul ih

end Ready
end UnitDistance.Model.Spec
