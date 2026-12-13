import UnitDistance.WordCount

/-! Restrict to D=3k+1. The slightly enlarged rectangle avoids a ceiling
case when D is square. Only the upper ratio of adjacent dimensions is
needed. -/
noncomputable section
namespace UnitDistance.Construction
open Plane Enumeration
open scoped Classical

def radius (k : ℕ) := Nat.sqrt (3*k+1) + 1
def sites (k : ℕ) := 3 * ways k
def dim (k : ℕ) := sites k * (4*radius k - 1)
def block (k : ℕ) : ℕ := 2 ^ dim k

theorem radius_two (k : ℕ) : 2 ≤ radius k := by
  have h : 1 ≤ Nat.sqrt (3*k+1) := Nat.le_sqrt.mpr (by omega)
  unfold radius; omega

theorem room (k : ℕ) : 3*k+1 < radius k * radius k := Nat.lt_succ_sqrt _

theorem square_bound (k : ℕ) : radius k * radius k ≤ 12 * (k+1) := by
  have hh : 1 ≤ Nat.sqrt (3*k+1) := Nat.le_sqrt.mpr (by omega)
  unfold radius
  have h := Nat.sqrt_le (3*k+1)
  nlinarith

theorem next_radius (k : ℕ) : radius (k+1) ≤ 2 * radius k := by
  have h : Nat.sqrt (3*(k+1)+1) < 2*radius k := by
    apply Nat.sqrt_lt.mpr
    nlinarith [room k]
  exact h

theorem sites_lower (k : ℕ) : 3 ≤ sites k := by
  have := ways_pos k
  unfold sites; omega

theorem dim_ge (k : ℕ) : 9 ≤ dim k ∧ radius k ≤ dim k := by
  have hr := radius_two k
  have h := Nat.mul_le_mul_right (4*radius k - 1) (sites_lower k)
  unfold dim; omega

theorem next_dim (k : ℕ) : dim (k+1) ≤ 192 * dim k := by
  have s : sites (k+1) ≤ 64*sites k := by
    unfold sites
    have := ways_upper_step k
    omega
  have r : 4*radius (k+1)-1 ≤ 3*(4*radius k - 1) := by
    have := next_radius k
    have := radius_two k
    omega
  unfold dim
  exact (Nat.mul_le_mul s r).trans_eq (by ring)

theorem pick_coords (k : ℕ) :
    ∃ E : Finset (Coord (radius k)), E.card = 3*k+1 := by
  have h : 3*k+1 ≤ (Finset.univ : Finset (Coord (radius k))).card := by
    rw [Finset.card_univ,rectangle_card]
    exact (room k).le
  obtain ⟨E,_,he⟩ := Finset.exists_subset_card_eq h
  exact ⟨E,he⟩

theorem sites_upper (k : ℕ) : sites k ≤ 3*3^(radius k * radius k) := by
  obtain ⟨E,h⟩ := pick_coords k
  rw [sites,← site_card h]
  exact site_upper E k

theorem block_bound (k : ℕ) :
    ∃ s : Finset Point, s.card = block k ∧ General s ∧
      sites k * (k+1) * block k ≤ 1536 * edges s := by
  obtain ⟨E,h⟩ := pick_coords k
  obtain ⟨s,hs,g,he⟩ := composition_bound E k
  have e : Fintype.card (Site E k) = sites k := site_card h
  have m : M (radius k) (Site E k) = dim k := by rw [M,e];rfl
  rw [m] at hs
  rw [m,e] at he
  refine ⟨s,hs,g,?_⟩
  have hb : block k = 2^(dim k-9) * 512 := by
    change 2^(dim k) = 2^(dim k-9) * 2^9
    rw [← pow_add,Nat.sub_add_cancel (dim_ge k).1]
  rw [hb,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right 512 he).trans_eq (by ring)

theorem locate (n : ℕ) (hn : block 0 ≤ n) :
    ∃ k, block k ≤ n ∧ n < block (k+1) := by
  have existsLarge : ∃ j, n < block j := by
    refine ⟨n*n,?_⟩
    have hl : n ≤ Nat.sqrt (3*(n*n)+1) := Nat.le_sqrt.mpr (by omega)
    have hr : n ≤ radius (n*n) := hl.trans (Nat.le_succ _)
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      (hr.trans (dim_ge _).2))
  have big := Nat.find_spec existsLarge
  have nz : Nat.find existsLarge ≠ 0 := fun h => (Nat.not_lt.mpr hn) (h ▸ big)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
  exact ⟨k,Nat.le_of_not_lt (Nat.find_min existsLarge (by omega : k < Nat.find existsLarge)),
    by rw [hk] at big; exact big⟩

end UnitDistance.Construction
