import UnitDistance.Concrete

/-! Clear all simple poles before testing the swapped determinant.
The formulas are valid in any integral domain, including a power series ring. -/

noncomputable section
namespace UnitDistance.Cleared

variable {I F : Type} [CommRing F]

structure Quad (F : Type) where
  a : F
  b : F
  c : F

def Quad.val (q : Quad F) (u : F) := q.a + u * (q.b + u*q.c)

structure Rep (I F : Type) where
  base : F
  row : I → Quad F

variable [Fintype I] [DecidableEq I]

def den (x : I → F) (s : F) : F := ∏ p, (s - x p)
def omitFactor (x : I → F) (p : I) (s : F) : F :=
  ∏ q ∈ Finset.univ.erase p, (s - x q)

def num (x : I → F) (f : Rep I F) (s t : F) : F :=
  den x s * f.base + (t-s) * ∑ p, omitFactor x p s * (f.row p).val (t-s)

def Swapped (x : I → F) (f g : Rep I F) : Prop :=
  ∀ s t, num x f s t * num x g t s - num x g s t * num x f t s = 0

theorem factor (x : I → F) (p : I) (s : F) :
    (s - x p) * omitFactor x p s = den x s :=
  Finset.mul_prod_erase _ (fun q => s - x q) (Finset.mem_univ p)

theorem at_pole (x : I → F) (f : Rep I F) (p : I) (t : F) :
    num x f (x p) t = (t - x p) * omitFactor x p (x p) * (f.row p).val (t - x p) := by
  unfold num
  rw [← factor x p, sub_self, zero_mul, zero_mul, zero_add, Finset.sum_eq_single p, mul_assoc]
  · intro q _ hq
    have eq : omitFactor x q (x p) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hq, Finset.mem_univ p⟩)
      exact sub_self _
    rw [eq, zero_mul]
  · simp

variable [IsDomain F]

theorem omit_ne {x : I → F} (hx : Function.Injective x) (p : I) :
    omitFactor x p (x p) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro q h
  exact sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp h).1.symm)

/-- The two-pole compatibility equation. No activity is needed for this step. -/
theorem two_poles {x : I → F} (hx : Function.Injective x) {f g : Rep I F}
    (h : Swapped x f g) {p q : I} (hpq : p ≠ q) :
    let d := x q - x p
    (f.row p).val d * (g.row q).val (-d) - (g.row p).val d * (f.row q).val (-d) = 0 := by
  dsimp only
  have hh := h (x p) (x q)
  simp only [at_pole] at hh
  rw [neg_sub]
  have m := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hx.ne hpq.symm)) (omit_ne hx p))
    (mul_ne_zero (sub_ne_zero.mpr (hx.ne hpq)) (omit_ne hx q))
  apply mul_left_cancel₀ m
  rw [mul_zero]
  convert hh using 1
  ring

end UnitDistance.Cleared
