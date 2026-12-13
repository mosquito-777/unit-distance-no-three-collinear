import UnitDistance.LogBounds

/-!
The main lower bound of UnitDistancesEN.pdf, including explicit constants.
`Plane.edges_eq_once` checks the orientation convention independently.
`finite_lower_bound` supplies actual finite sets. `unitDistanceLowerBound`
states the result using the maximum, which is shown to be attained.
-/
noncomputable section
namespace UnitDistance
open Construction Plane Real

namespace Plane
variable {s : Finset Point}

theorem dist_flip (p q : Point) : dist2 p q = dist2 q p := by
  unfold dist2;ring

def flip (e : Ordered s) : Ordered s :=
  ⟨(e.val.2,e.val.1),(dist_flip _ _).trans e.property⟩

def Forward (e : Ordered s) :=
  Fintype.equivFin ↥s e.val.1 < Fintype.equivFin ↥s e.val.2

instance (e : Ordered s) : Decidable (Forward e) := by unfold Forward; infer_instance

theorem flip_iff (e : Ordered s) : Forward (flip e) ↔ ¬ Forward e := by
  have ne : e.val.1 ≠ e.val.2 := by
    intro h
    have d := e.property
    rw [h] at d
    simp [dist2] at d
  have h := (Fintype.equivFin ↥s).injective.ne ne
  simp only [Forward,flip,not_lt]
  exact (lt_iff_le_and_ne.trans (and_iff_left h.symm))

/-- Counting both orientations and dividing by two is exactly the same
as counting only pairs in increasing order of a fixed enumeration. -/
theorem edges_eq_once (s : Finset Point) :
    edges s = Fintype.card {e : Ordered s // Forward e} := by
  let eq : {e : Ordered s // Forward e} ≃ {e : Ordered s // ¬ Forward e} :=
    { toFun := fun e => ⟨flip e.val,fun h => (flip_iff e.val).mp h e.property⟩
      invFun := fun e => ⟨flip e.val,(flip_iff e.val).mpr e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr eq
  rw [Fintype.card_subtype_compl] at h
  have b := Fintype.card_subtype_le (fun e : Ordered s => Forward e)
  unfold edges
  omega

def values (n : ℕ) : Set ℕ := {m | ∃ s : Finset Point, s.card = n ∧ General s ∧ edges s = m}

theorem bounded (n : ℕ) : BddAbove (values n) := by
  refine ⟨n*n,?_⟩
  rintro m ⟨s,hs,_,rfl⟩
  have h := Fintype.card_subtype_le (fun e : ↥s × ↥s => dist2 e.1.val e.2.val = 1)
  rw [Fintype.card_prod,Fintype.card_coe,hs] at h
  exact (Nat.div_le_self _ 2).trans h
end Plane

/-- The maximum number of unordered unit-distance pairs among n distinct
rational planar points with no collinear triple. -/
def uQ (n : ℕ) : ℕ := sSup (Plane.values n)

theorem maximum_attained (n : ℕ) :
    ∃ s : Finset Point, s.card = n ∧ General s ∧ edges s = uQ n := by
  apply Nat.sSup_mem _ (Plane.bounded n)
  obtain ⟨s,hs,hg,_⟩ := Plane.copies ∅ (by simp [General]) 0 n
  exact ⟨edges s,s,by simpa using hs,hg,rfl⟩

theorem threshold : block 0 = 2097152 := by decide

/-- A constructive lower-bound statement in terms of a finite rational set. -/
theorem finite_lower_bound (n : ℕ) (hn : 2097152 ≤ n) :
    ∃ s : Finset (ℚ × ℚ), s.card = n ∧ Plane.General s ∧
      (1 / 424673280 : ℝ) * (n:ℝ) * log (n:ℝ) * √(log (log (n:ℝ))) ≤
        (Plane.edges s : ℝ) := by
  obtain ⟨k,u,_,hnext,hu,g,h⟩ := all_sizes n (by rw [threshold];exact hn)
  refine ⟨u,hu,g,?_⟩
  have he : (n:ℝ) * (sites k:ℝ) * ((k:ℝ)+1) ≤ 3072 * (edges u:ℝ) := by exact_mod_cast h
  have hl := log_factor (show 1 < n by omega) hnext
  calc
    _ = ((n:ℝ)/424673280) * (log (n:ℝ)*√(log (log (n:ℝ)))) := by ring
    _ ≤ ((n:ℝ)/424673280) * (138240 * (sites k:ℝ) * ((k:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = ((n:ℝ) * (sites k:ℝ) * ((k:ℝ)+1)) / 3072 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num : (0:ℝ) < 3072)).mpr (by rwa [mul_comm _ (3072:ℝ)])

theorem explicit_lower_bound (n : ℕ) (hn : 2097152 ≤ n) :
    (1 / 424673280 : ℝ) * (n:ℝ) * log (n:ℝ) * √(log (log (n:ℝ))) ≤ (uQ n:ℝ) := by
  obtain ⟨s,hs,hg,he⟩ := finite_lower_bound n hn
  have h : edges s ≤ uQ n := le_csSup (Plane.bounded n) ⟨s,hs,hg,rfl⟩
  exact he.trans (by exact_mod_cast h)

/-- The theorem of the English manuscript. There are no construction
hypotheses or typeclass parameters in this statement. -/
theorem unitDistanceLowerBound :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      c * (n:ℝ) * Real.log (n:ℝ) * Real.sqrt (Real.log (Real.log (n:ℝ))) ≤ (uQ n:ℝ) :=
  ⟨1 / 424673280, by norm_num, 2097152, explicit_lower_bound⟩

end UnitDistance
