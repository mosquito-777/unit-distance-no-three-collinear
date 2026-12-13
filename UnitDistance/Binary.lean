import UnitDistance.Concrete
import Mathlib.Algebra.Field.ZMod

/-! Binary Laurent data at a site. Shift X by Z^m and Y by Z^(2m) before
reducing the integer polynomial identity. No map from ℚ(Z) to characteristic
two is used. The bit arrays are the vertices themselves, not arbitrary signs. -/
noncomputable section
namespace UnitDistance.Model
open Polynomial

abbrev F₂ := ZMod 2

def liftZ : ℤ[X] →+* K :=
  (algebraMap ℚ[X] K).comp (mapRingHom (Int.castRingHom ℚ))

theorem liftZ_inj : Function.Injective liftZ :=
  (RatFunc.algebraMap_injective ℚ).comp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

theorem liftZ_X : liftZ X = Z := by
  change algebraMap ℚ[X] K (Polynomial.map (Int.castRingHom ℚ) X) = Z
  rw [Polynomial.map_X]
  rfl

def modTwo : ℤ[X] →+* F₂[X] := mapRingHom (Int.castRingHom F₂)
theorem modTwo_X : modTwo X = X := Polynomial.map_X _

structure Labels (L : Type) where
  m : ℕ
  e : L → ℕ
  inj : Function.Injective e
  bound : ∀ k, e k ≤ 3*m

namespace Labels
variable {L : Type} [Fintype L] (A : Labels L)

/-- e k = m + k in the Laurent convention. Then 3m - e k = 2m - k. -/
def PX (a : L → Bool) : ℤ[X] := ∑ k, if a k then X ^ A.e k else 0

def PY (a : L → Bool) : ℤ[X] :=
  ∑ k, if a k then (X ^ A.e k)^2 + 2*X^(3*A.m - A.e k) else 0

def sx (a : L → Bool) := liftZ (A.PX a) / Z ^ A.m
def sy (a : L → Bool) := liftZ (A.PY a) / Z ^ (2*A.m)

theorem coeff_bit (a : L → Bool) (k : L) :
    (modTwo (A.PX a)).coeff (A.e k) = if a k then 1 else 0 := by
  classical
  rw [PX, map_sum, finset_sum_coeff, Finset.sum_eq_single k]
  · cases h : a k <;> simp [modTwo_X, coeff_X_pow]
  · intro j _ hj
    cases h : a j <;> simp [modTwo_X, coeff_X_pow, A.inj.ne hj.symm]
  · simp

theorem mod_inj : Function.Injective (fun a => modTwo (A.PX a)) := by
  intro a b h
  dsimp only at h
  funext k
  have e : (if a k then (1 : F₂) else 0) = if b k then 1 else 0 := by
    rw [← A.coeff_bit, ← A.coeff_bit, h]
  cases ha : a k <;> cases hb : b k <;> simp_all

theorem sx_inj : Function.Injective A.sx := by
  intro a b h
  apply A.mod_inj
  exact congrArg modTwo (liftZ_inj ((div_left_inj' (Z_indeterminate.powerNe A.m)).mp h))

theorem frob (a : L → Bool) :
    modTwo (A.PY a) = modTwo (A.PX a) ^ 2 := by
  have ht : (2 : F₂[X]) = 0 := by simpa using CharP.cast_eq_zero F₂[X] 2
  rw [PY, PX, map_sum, map_sum, ← frobenius_def, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases h : a j <;> simp [frobenius_def, show modTwo 2 = 0 by
    rw [show (2:ℤ[X]) = 1+1 by ring, map_add, map_one, one_add_one_eq_two, ht]]

theorem reduce_cross {a b c d : ℤ[X]} (m n : ℕ)
    (h : liftZ a / Z ^ m * (liftZ b / Z ^ n) -
      liftZ c / Z ^ m * (liftZ d / Z ^ n) = 0) :
    modTwo a * modTwo b - modTwo c * modTwo d = 0 := by
  rw [← mul_div_mul_comm, ← mul_div_mul_comm, ← sub_div] at h
  have e : a*b-c*d = 0 := by
    apply liftZ_inj
    rw [map_sub, map_mul, map_mul, map_zero]
    exact (div_eq_zero_iff.mp h).resolve_right
      (mul_ne_zero (Z_indeterminate.powerNe m) (Z_indeterminate.powerNe n))
  rw [← map_mul, ← map_mul, ← map_sub, e, map_zero]

/-- A zero X,Y determinant forces two of the local binary words to coincide. -/
theorem binary (a b c : L → Bool)
    (h : (A.sx b - A.sx a) * (A.sy c - A.sy a) -
      (A.sx c - A.sx a) * (A.sy b - A.sy a) = 0) :
    b = a ∨ c = a ∨ b = c := by
  unfold sx sy at h
  simp only [← sub_div, ← map_sub] at h
  have e := reduce_cross _ _ h
  simp only [map_sub, frob, ← sub_pow_char] at e
  let u := modTwo (A.PX b) - modTwo (A.PX a)
  let v := modTwo (A.PX c) - modTwo (A.PX a)
  have he : u * v * (v-u) = 0 := by
    rw [show u * v * (v-u) = u*v^2 - v*u^2 by ring]
    exact e
  rcases mul_eq_zero.mp he with huv | heq
  · rcases mul_eq_zero.mp huv with hu|hv
    · exact Or.inl (A.mod_inj (sub_eq_zero.mp hu))
    · exact Or.inr (Or.inl (A.mod_inj (sub_eq_zero.mp hv)))
  · exact Or.inr (Or.inr (A.mod_inj (sub_left_inj.mp (sub_eq_zero.mp heq).symm)))

end Labels
end UnitDistance.Model
