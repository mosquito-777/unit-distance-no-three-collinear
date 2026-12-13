import UnitDistance.Compositions

/-! Nonvacuity, dimension control and the choice of coordinates. -/
noncomputable section
namespace UnitDistance.Construction
open Plane Enumeration
open scoped Classical
variable {r : ℕ}

theorem rectangle_card : Fintype.card (Coord r) = r*r := by
  let eq : Coord r ≃ Fin r × Fin r :=
    Equiv.ofBijective index ⟨index_inj,by
      rintro ⟨i,j⟩
      refine ⟨⟨i.val+1,r+1+j.val,by omega,by omega,by omega,by omega⟩,?_⟩
      apply Prod.ext <;> apply Fin.ext <;> simp [index]⟩
  rw [Fintype.card_congr eq,Fintype.card_prod,Fintype.card_fin]

theorem assign (xs : List (Coord r)) (ys : List Letter)
    (nd : xs.Nodup) (len : xs.length = ys.length) :
    ∃ f : Word r, xs.map f = ys ∧ ∀ e, e ∉ xs → f e = .zero := by
  induction xs generalizing ys with
  | nil =>
    cases ys
    · exact ⟨fun _ => .zero,rfl,fun _ _ => rfl⟩
    · simp at len
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      obtain ⟨na,nxs⟩ := List.nodup_cons.mp nd
      obtain ⟨f,hf,off⟩ := ih ys nxs (by simpa using len)
      refine ⟨Function.update f a b,?_,?_⟩
      · rw [List.map_cons,Function.update_self,← hf]
        congr 1
        exact List.map_congr_left fun e he => Function.update_of_ne
          (fun eq : e = a => na (eq ▸ he)) _ _
      · intro e he
        simp only [List.mem_cons,not_or] at he
        rw [Function.update_of_ne he.1,off e he.2]

theorem site_pos (E : Finset (Coord r)) (k : ℕ) (h : E.card = 3*k+1) :
    0 < Fintype.card (Site E k) := by
  let ys := List.replicate (k+1) Letter.zero ++ List.replicate k Letter.one ++ List.replicate k Letter.two
  obtain ⟨f,hf,off⟩ := assign E.toList ys E.nodup_toList (by simp [ys,h];omega)
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨(.first,f),?_,?_⟩⟩
  · simpa using off
  · intro j
    cases j <;> simp [hf,ys,letter,List.count_replicate]

theorem site_upper (E : Finset (Coord r)) (k : ℕ) :
    Fintype.card (Site E k) ≤ 3 * 3^(r*r) := by
  have h := Fintype.card_le_of_injective (fun p : Site E k => p.val) Subtype.val_injective
  simpa only [Fintype.card_prod,layer_card,Word,Fintype.card_fun,letter_card,rectangle_card] using h

theorem family_bound (r k : ℕ) (enough : 3*k+1 ≤ r*r) :
    ∃ (P : ℕ) (s : Finset Point), 0 < P ∧ P ≤ 3*3^(r*r) ∧
      s.card = 2^(P*(4*r-1)) ∧ General s ∧
      P*(k+1)*2^(P*(4*r-1)-9) ≤ 3*edges s := by
  have h : 3*k+1 ≤ (Finset.univ : Finset (Coord r)).card := by
    rw [Finset.card_univ,rectangle_card]; exact enough
  obtain ⟨E,_,he⟩ := Finset.exists_subset_card_eq h
  obtain ⟨s,hs,hg,hb⟩ := composition_bound E k
  exact ⟨Fintype.card (Site E k),s,site_pos E k he,site_upper E k,hs,hg,hb⟩

end UnitDistance.Construction
