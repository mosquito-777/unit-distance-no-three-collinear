import UnitDistance.Copies

/-! Interpolation uses only the two adjacent dimensions and the elementary
inequality n ≤ 2 b floor(n/b) for b ≤ n. -/
noncomputable section
namespace UnitDistance.Construction
open Plane

theorem cover {n b : ℕ} (hb : 0 < b) (h : b ≤ n) :
    n ≤ 2 * (n / b) * b := by
  have hq := Nat.div_pos h hb
  have hmm := Nat.mod_lt n hb
  have he := Nat.div_add_mod n b
  have hm := Nat.le_mul_of_pos_right b hq
  rw [Nat.mul_assoc,Nat.mul_comm (n/b)]
  omega

theorem all_sizes (n : ℕ) (hn : block 0 ≤ n) :
    ∃ (k : ℕ) (u : Finset Point), block k ≤ n ∧ n < block (k+1) ∧ u.card = n ∧
      General u ∧ n * sites k * (k+1) ≤ 3072 * edges u := by
  obtain ⟨k,hb,hnext⟩ := locate n hn
  obtain ⟨s,hs,g,h⟩ := block_bound k
  obtain ⟨u,hu,gu,huge⟩ := Plane.copies s g (n / block k) (n % block k)
  rw [hs, Nat.mul_comm, Nat.div_add_mod] at hu
  have pos : 0 < block k := Nat.pow_pos (by decide)
  refine ⟨k,u,hb,hnext,hu,gu,?_⟩
  calc
    _ ≤ 2 * (n / block k) * block k * sites k * (k+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (cover pos hb))
    _ = 2 * (n / block k) * (sites k * (k+1) * block k) := by ring
    _ ≤ 2 * (n / block k) * (1536 * edges s) := Nat.mul_le_mul_left _ h
    _ = 3072 * (n / block k * edges s) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ huge

end UnitDistance.Construction
