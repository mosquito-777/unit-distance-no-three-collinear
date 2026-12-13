import UnitDistance.ThreeCases

/-! Finish the section 5 argument without the missing-pair/spread route.
All hypotheses on grouped sums come from membership in the mask span. -/
noncomputable section
namespace UnitDistance.Cases
open Model Model.Spec SpanModel

section
variable {I L : Type} {r : ℕ} [Fintype I] [Fintype L]
  {S : Scheme r I L} {D : Tags r L} {a b c : Cube I L}

theorem every_layer (hab : Balanced S D a b) (ba : b ≠ a)
    (uniq : ∀ p q, S.G.layer p = S.G.layer q → b p ≠ a p → b q ≠ a q → p = q)
    (i : Layer) : ¬ Agrees S.G i a b := by
  intro e
  obtain ⟨p,hp⟩ := Function.ne_iff.mp ba
  obtain ⟨k,hk⟩ := changed hp
  have h : groupSum S.G a b k (S.G.layer p) (fun _ => 1) = 0 := by
    rw [hab.labels k _ i]
    exact Balanced.group_zero (fun t ht _ => e t ht)
  obtain ⟨q,ne,eq,_,hq⟩ := Balanced.group_mate (p:=p) rfl hk one_ne_zero h
  exact ne (uniq q p eq hq hp)

theorem one_site_impossible (hab : Balanced S D a b) (hac : Balanced S D a c)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (single : ∀ p q, S.G.layer p = S.G.layer q → Moves a b c p → Moves a b c q → p = q) :
    False := by
  have nab := every_layer hab ba (fun p q e u v => single p q e (Or.inl u) (Or.inl v))
  have nac := every_layer hac ca (fun p q e u v => single p q e (Or.inr u) (Or.inr v))
  have move (p) (u : c p ≠ b p) : Moves a b c p := by
    by_cases h : b p = a p
    · exact Or.inr (by rw [← h];exact u)
    · exact Or.inl h
  have nbc := every_layer (hab.sub hac) cb
    (fun p q e u v => single p q e (move p u) (move q v))
  have find (i) : ∃ p, S.G.layer p = i ∧ b p ≠ a p := by
    by_contra! none
    exact nab i none
  obtain ⟨p,ep,hp⟩ := find .first
  obtain ⟨q,eq,hq⟩ := find .second
  have mp : Moves a b c p := Or.inl hp
  have mq : Moves a b c q := Or.inl hq
  have hpq : p ≠ q := by rintro rfl; rw [ep] at eq; contradiction
  obtain ⟨e,hem,hd⟩ := S.G.diff hpq
  have cp : c p ≠ a p := by
    intro ec
    apply nac (S.G.layer p)
    intro t et
    by_contra ne
    exact ne ((single t p et (Or.inr ne) mp) ▸ ec)
  have h1 := hab.singleton hp (fun t ht h => single t p ht (Or.inl h) mp)
    (fun t ht h => single t q ht (Or.inl h) mq) hem hd
  have h2 := hac.singleton cp (fun t ht h => single t p ht (Or.inr h) mp)
    (fun t ht h => single t q ht (Or.inr h) mq) hem hd
  apply nbc (S.G.layer p)
  intro t et
  by_cases m : Moves a b c t
  · rw [single t p et m mp]
    funext k
    apply bit_unique
    simpa only [ne_eq, diff_zero] using (h2 k).trans (h1 k).symm
  · simp only [Moves, not_or, not_not] at m
    exact m.2.trans m.1.symm


end

variable {I : Type} {r : ℕ} [Fintype I] [DecidableEq I]
    {G : Grid r I} {a b c : Vertex r I}

theorem paper_not_flat (ab : InCoset G a b) (ac : InCoset G a c)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) : ¬ (layout G).Flat a b c := by
  intro bad
  have h := of_coset ab ac ba ca cb bad
  apply one_site_impossible (same_of_coset ab) (same_of_coset ac) ba ca cb
  intro p q he hp hq
  exact h.single he (((layout G).moves_iff a b c p).mp hp)
    (((layout G).moves_iff a b c q).mp hq)

theorem paper_exclusion (ab : InCoset G a b) (ac : InCoset G a c)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    ∃ s t, repMap G (binaryArray b-binaryArray a) s t * repMap G (binaryArray c-binaryArray a) t s -
      repMap G (binaryArray c-binaryArray a) s t * repMap G (binaryArray b-binaryArray a) t s ≠ 0 := by
  simp only [bit_difference]
  by_contra! h
  exact paper_not_flat ab ac ba ca cb h

end UnitDistance.Cases
