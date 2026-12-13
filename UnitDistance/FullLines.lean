import UnitDistance.FullWords

/-! Mark a copy of the extra letter in any one layer. Replacing that
copy by all three letters recovers exactly one line. -/
noncomputable section
namespace UnitDistance.Full
open Model Model.Spec Construction Enumeration Plane
open scoped Classical
variable {r : ℕ} {E : Finset (Coord r)} {m : Counts} {l : Layer}

abbrev Marked (E : Finset (Coord r)) (m : Counts) (i : Layer) :=
  Σ w : Words E (extra m i), ↥(places E w.val (letter i))

theorem mark_mem (a : Marked E m l) : a.2.val ∈ E ∧ a.1.val a.2.val = letter l :=
  Finset.mem_filter.mp a.2.property

def replaceAt (a : Marked E m l) (i : Layer) : Sites E m := by
  let w := a.1.val
  let e := a.2.val
  let v := Function.update w e (letter i)
  have mem : e ∈ E := (mark_mem a).1
  refine ⟨i,v,?_,?_⟩
  · intro f hf
    have ne : f ≠ e := fun eq => hf (eq.symm ▸ mem)
    change v f = _
    rw [show v f = w f from Function.update_of_ne ne _ _]
    exact a.1.property.1 f hf
  · intro j
    have pe := List.perm_cons_erase (show e ∈ E.toList by simpa using mem)
    have same : (E.toList.erase e).map v = (E.toList.erase e).map w := by
      apply List.map_congr_left
      intro f hf
      exact Function.update_of_ne (fun h => E.nodup_toList.not_mem_erase (h ▸ hf)) _ _
    have h : (E.toList.map w).count j = m j + if letter l = j then 1 else 0 :=
      a.1.property.2 j
    have we : w e = letter l := (mark_mem a).2
    rw [(pe.map w).count_eq,List.map_cons,List.count_cons,we] at h
    simp only [beq_iff_eq] at h
    have tail := Nat.add_right_cancel h
    change (E.toList.map v).count j = m j + if letter i = j then 1 else 0
    rw [(pe.map v).count_eq,List.map_cons,same,List.count_cons,tail,
      show v e = letter i from Function.update_self _ _ _]
    simp only [beq_iff_eq]


def fromMark (a : Marked E m l) : Line (completeGrid E m) where
  e := a.2.val
  mem := by simpa [completeGrid] using (mark_mem a).1
  site := replaceAt a
  layer := fun _ => rfl
  outside := by
    intro i j f _ ne
    change Function.update a.1.val a.2.val (letter i) f =
      Function.update a.1.val a.2.val (letter j) f
    rw [Function.update_of_ne ne,Function.update_of_ne ne]
  fill := by simp [completeGrid,replaceAt,Function.update_self,letter]

theorem mark_inj : Function.Injective (fromMark (E:=E) (m:=m) (l:=l)) := by
  have recover (a : Marked E m l) : ((fromMark a).site l).2.val = a.1.val := by
    change Function.update a.1.val a.2.val (letter l) = _
    exact (congrArg (Function.update a.1.val a.2.val) (mark_mem a).2.symm).trans (Function.update_eq_self _ _)
  rintro ⟨x,e⟩ ⟨y,f⟩ eq
  have he : e.val = f.val := congrArg Line.e eq
  have h : x = y := Subtype.ext ((recover ⟨x,e⟩).symm.trans
    ((congrArg (fun z => (z.site l).2.val) eq).trans (recover ⟨y,f⟩)))
  subst y
  rw [show e = f from Subtype.ext he]

theorem mark_surj : Function.Surjective (fromMark (E:=E) (m:=m) (l:=l)) := by
  intro L
  have fill (i) : (L.site i).2.val L.e = letter i := by
    cases i
    · exact L.fill.1
    · exact L.fill.2.1
    · exact L.fill.2.2
  have lay : (L.site l).1 = l := L.layer _
  let w : Words E (extra m l) :=
    ⟨(L.site l).2.val,by simpa only [lay] using (L.site l).2.property⟩
  have mem : L.e ∈ E := by simpa [completeGrid] using L.mem
  let a : Marked E m l := ⟨w,L.e,Finset.mem_filter.mpr ⟨mem,fill l⟩⟩
  refine ⟨a,line_eq ?_⟩
  funext i
  apply site_ext
  intro f hf
  change Function.update (L.site l).2.val L.e (letter i) f = (L.site i).2.val f
  by_cases ne : f = L.e
  · rw [ne,Function.update_self,fill]
  · rw [Function.update_of_ne ne]
    exact L.outside l i f (by simpa [completeGrid] using hf) ne

theorem marked_count (E : Finset (Coord r)) (m : Counts) (i : Layer) :
    Fintype.card (Line (completeGrid E m)) =
    Fintype.card (Words E (extra m i)) * (m (letter i)+1) := by
  have h (w : Words E (extra m i)) : (places E w.val (letter i)).card = m (letter i)+1 := by
    rw [card_places,w.property.2]; simp [extra]
  let e := Equiv.ofBijective (fromMark (E:=E) (m:=m) (l:=i)) ⟨mark_inj,mark_surj⟩
  rw [← Fintype.card_congr e]
  unfold Marked
  rw [Fintype.card_sigma]
  simp [h]

def lineNumber (m : Counts) := (total m+1).factorial / fact m
def layerSize (m : Counts) (i : Layer) := (total m+1).factorial / fact (extra m i)
def P (m : Counts) := ∑ i, layerSize m i

theorem layer_count (size : E.card = total m + 1) (i : Layer) :
    Fintype.card (Words E (extra m i)) = layerSize m i := by
  have h := word_count (m:=extra m i) (size.trans (total_extra m i).symm)
  rw [size] at h
  unfold layerSize
  rw [← h,Nat.mul_div_cancel _ (fact_pos _)]

theorem line_count (size : E.card = total m + 1) :
    Fintype.card (Line (completeGrid E m)) = lineNumber m := by
  have h := word_count (m:=extra m .first) (size.trans (total_extra m .first).symm)
  rw [size,fact_extra,← Nat.mul_assoc] at h
  rw [marked_count E m .first,lineNumber,← h,Nat.mul_div_cancel _ (fact_pos _)]

theorem dimension_formula (size : E.card = total m + 1) :
    M r (Sites E m) = P m * (4*r-1) := by
  unfold M Sites P
  rw [Fintype.card_sigma]
  simp only [layer_count size]

theorem exact_unit_graph (E : Finset (Coord r)) (m : Counts) (size : E.card = total m+1) :
    ∃ q : Vertex r (Sites E m) → Point, Placement q ∧
      (∀ a b, dist2 (q a) (q b) = 1 ↔ Adj (completeGrid E m) a b ∨ Adj (completeGrid E m) b a) ∧
      (Finset.univ.image q).card = 2^(P m * (4*r-1)) ∧ General (Finset.univ.image q) ∧
      edges (Finset.univ.image q) = (E.card.factorial / fact m) * 2^(P m * (4*r-1)-9) := by
  have h := exact_realization (complete_profile E m)
  rw [dimension_formula size,line_count size,lineNumber,← size] at h
  exact h

end UnitDistance.Full
