import UnitDistance.Masks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The 4r-1 labels of the full rectangle, in the order
1,...,2r,-(r+2),...,-3r. The arrays use exponents translated by 3r. -/
noncomputable section
namespace UnitDistance.Model
variable {r : ℕ}
abbrev Label (r : ℕ) := Fin (4*r-1)

def lab (r : ℕ) : Labels (Label r) where
  m := 3*r
  e k := if k.val < 2*r then 3*r+k.val+1 else 4*r-2-k.val
  inj := by
    intro k l h
    apply Fin.ext
    dsimp only at h
    split at h <;> split at h <;> omega
  bound := by intro k; split <;> omega

def tags (r : ℕ) : Tags r (Label r) where
  cls k := if k.val < r then .first else if k.val < 2*r then .second else .third
  tag e i := by
    have := e.lo
    have := e.mid
    have := e.high
    have := e.hi
    exact match i with
      | .first => ⟨e.i-1,by omega⟩
      | .second => ⟨e.j-1,by omega⟩
      | .third => ⟨r+e.i+e.j-2,by omega⟩
  belongs := by
    intro e i
    have := e.lo
    have := e.mid
    have := e.high
    have := e.hi
    cases i <;> dsimp only <;> split_ifs <;> first | rfl | omega
  unique := by
    intro a b h
    have u := congrArg Fin.val (congrFun h .first)
    have v := congrArg Fin.val (congrFun h .second)
    dsimp only at u v
    cases a; cases b
    simp only [Coord.mk.injEq]
    dsimp only at u v
    constructor <;> omega

theorem tag_exponents (e : Coord r) :
    (lab r).e ((tags r).tag e .first) = 3*r+e.i ∧
    (lab r).e ((tags r).tag e .second) = 3*r+e.j ∧
    (lab r).e ((tags r).tag e .third) = 3*r-(e.i+e.j) := by
  have := e.lo
  have := e.mid
  have := e.high
  have := e.hi
  simp only [tags,lab]
  split_ifs <;> omega

namespace Labels
open Polynomial
variable {L : Type} (A : Labels L)

def u (k : L) := Z ^ A.e k / Z ^ A.m
def w (k : L) := ((Z ^ A.e k)^2 + 2 * Z ^ (3*A.m - A.e k)) / Z ^ (2*A.m)

theorem u_ne (k : L) : A.u k ≠ 0 :=
  div_ne_zero (Z_indeterminate.powerNe _) (Z_indeterminate.powerNe _)

theorem w_eq (k : L) : A.w k = (A.u k)^2 + 2 * (A.u k)⁻¹ := by
  have m := Z_indeterminate.powerNe A.m
  have n := Z_indeterminate.powerNe (A.e k)
  have e : Z^(3*A.m - A.e k) * Z^(A.e k) = (Z^A.m)^3 := by
    rw [← pow_add, Nat.sub_add_cancel (A.bound k), mul_comm 3, pow_mul]
  unfold w u
  rw [mul_comm 2 A.m, pow_mul, inv_div]
  field_simp
  linear_combination 2 * e

variable [Fintype L]
theorem sx_sum (a : L → Bool) : A.sx a = ∑ k, bit (a k) * A.u k := by
  rw [sx,PX,map_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  cases h : a k <;> simp [bit,u,liftZ_X,div_eq_mul_inv]

theorem sy_sum (a : L → Bool) : A.sy a = ∑ k, bit (a k) * A.w k := by
  rw [sy,PY,map_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have ht : liftZ 2 = 2 := by rw [show (2:ℤ[X]) = 1+1 by ring, map_add,map_one,one_add_one_eq_two]
  cases h : a k <;> simp [bit,w,liftZ_X,ht,div_eq_mul_inv]

end Labels

def sum3 {L : Type} (D : Tags r L) (e : Coord r) (f : L → K) :=
  f (D.tag e .first) + f (D.tag e .second) + f (D.tag e .third)

theorem sum_u (e : Coord r) : sum3 (tags r) e (lab r).u = v Z e := by
  obtain ⟨ha,hb,hc⟩ := tag_exponents e
  have hle : e.i+e.j ≤ 3*r := by have := e.mid; have := e.hi; omega
  have he : Z^(3*r-(e.i+e.j)) = Z^(3*r) * (Z^(e.i+e.j))⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff (Z_indeterminate.powerNe _),
      ← pow_add, Nat.sub_add_cancel hle]
  unfold sum3 Labels.u v
  rw [ha,hb,hc,he,← Int.natCast_add,zpow_neg,zpow_natCast]
  change Z^(3*r+e.i) / Z^(3*r) + Z^(3*r+e.j) / Z^(3*r) +
    Z^(3*r) * _ / Z^(3*r) = _
  rw [pow_add Z (3*r), pow_add Z (3*r)]
  simp only [mul_div_cancel_left₀ _ (Z_indeterminate.powerNe _)]

theorem prod_u (e : Coord r) :
    (lab r).u ((tags r).tag e .first) * (lab r).u ((tags r).tag e .second) *
    (lab r).u ((tags r).tag e .third) = 1 := by
  obtain ⟨ha,hb,hc⟩ := tag_exponents e
  unfold Labels.u
  rw [ha,hb,hc,div_mul_div_comm,div_mul_div_comm,← pow_add,← pow_add,← pow_add,← pow_add]
  have he : 3*r+e.i+(3*r+e.j)+(3*r-(e.i+e.j)) = (lab r).m+(lab r).m+(lab r).m := by
    have := e.mid; have := e.hi; dsimp [lab]; omega
  rw [he,div_self (Z_indeterminate.powerNe _)]

theorem three_square {a b c : K} (h : a*b*c = 1) :
    a^2 + 2*a⁻¹ + (b^2 + 2*b⁻¹) + (c^2 + 2*c⁻¹) = (a+b+c)^2 := by
  have ha : a⁻¹ = b*c := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, h])
  have hb : b⁻¹ = a*c := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, mul_comm b, h])
  have hc : c⁻¹ = a*b := inv_eq_of_mul_eq_one_right (by rw [mul_comm, h])
  rw [ha,hb,hc]; ring

theorem sum_w (e : Coord r) : sum3 (tags r) e (lab r).w = v Z e ^ 2 := by
  rw [← sum_u]
  simp only [sum3,Labels.w_eq]
  exact three_square (prod_u e)

end UnitDistance.Model
