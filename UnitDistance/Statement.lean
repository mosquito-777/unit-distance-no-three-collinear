import UnitDistance.PaperExclusion

/-! The public statement is entirely in terms of rational coordinates,
finite sets, an enumeration, and the real logarithm and square root.
The inequality counts a pair just when its first index is smaller. -/
noncomputable section
namespace UnitDistance
open Real

theorem numbered_edges {n : ℕ} (s : Finset (ℚ × ℚ)) (hs : s.card = n) :
    ∃ idx : ↥s ≃ Fin n, Plane.edges s = Fintype.card
      {e : ↥s × ↥s // (e.2.val.1-e.1.val.1)^2 + (e.2.val.2-e.1.val.2)^2 = 1 ∧
        idx e.1 < idx e.2} := by
  let h := (Fintype.card_coe s).trans hs
  let idx := (Fintype.equivFin ↥s).trans (finCongr h)
  have ord (x y : ↥s) : idx x < idx y ↔ Fintype.equivFin ↥s x < Fintype.equivFin ↥s y :=
    Fin.cast_lt_cast h
  let U := {e : ↥s × ↥s // (e.2.val.1-e.1.val.1)^2 + (e.2.val.2-e.1.val.2)^2 = 1 ∧
    idx e.1 < idx e.2}
  let equiv : {e : Plane.Ordered s // Plane.Forward e} ≃ U :=
    { toFun := fun e => ⟨e.val.val,e.val.property,(ord _ _).mpr e.property⟩
      invFun := fun e => ⟨⟨e.val,e.property.1⟩,(ord _ _).mp e.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨idx,(Plane.edges_eq_once s).trans (Fintype.card_congr equiv)⟩

theorem unitDistanceLowerBound_unfolded (n : ℕ) (hn : 2097152 ≤ n) :
    ∃ s : Finset (ℚ × ℚ), s.card = n ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, b ≠ a → c ≠ a → c ≠ b →
        (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0) ∧
      ∃ idx : ↥s ≃ Fin n,
        (1 / 424673280 : ℝ) * (n:ℝ) * log (n:ℝ) * √(log (log (n:ℝ))) ≤
          (Fintype.card {e : ↥s × ↥s //
            (e.2.val.1-e.1.val.1)^2 + (e.2.val.2-e.1.val.2)^2 = 1 ∧ idx e.1 < idx e.2} : ℝ) := by
  obtain ⟨s,hs,hg,h⟩ := finite_lower_bound n hn
  obtain ⟨idx,he⟩ := numbered_edges s hs
  exact ⟨s,hs,hg,idx,by rw [← he]; exact h⟩

end UnitDistance
