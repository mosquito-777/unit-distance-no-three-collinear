import UnitDistance.ExactCount

/-! Complete word layers, allowing arbitrary multiplicities of the three
letters off the distinguished coordinate. -/
noncomputable section
namespace UnitDistance.Full
open Model Model.Spec Construction
open scoped Classical

abbrev Counts := Letter → ℕ
def total (m : Counts) := m .zero + m .one + m .two
def fact (m : Counts) := (m .zero).factorial * (m .one).factorial * (m .two).factorial
def extra (m : Counts) (i : Layer) (j : Letter) := m j + if letter i = j then 1 else 0

theorem total_extra (m : Counts) (i : Layer) : total (extra m i) = total m+1 := by
  cases i <;> simp [total,extra,letter] <;> omega

theorem fact_extra (m : Counts) (i : Layer) :
    fact (extra m i) = (m (letter i)+1) * fact m := by
  cases i <;> simp [fact,extra,letter,Nat.factorial_succ] <;> ring

theorem fact_pos (m : Counts) : 0 < fact m :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

variable {r : ℕ} {E : Finset (Coord r)} {m : Counts}

def Fits (E : Finset (Coord r)) (m : Counts) (w : Word r) : Prop :=
  (∀ e, e ∉ E → w e = .zero) ∧ ∀ j, (E.toList.map w).count j = m j
abbrev Words (E : Finset (Coord r)) (m : Counts) := {w // Fits E m w}
abbrev Sites (E : Finset (Coord r)) (m : Counts) := Σ i, Words E (extra m i)

abbrev Selections (E : Finset (Coord r)) (m : Counts) :=
  Σ x : ↥(E.powersetCard (m .zero)), ↥((E \ x.val).powersetCard (m .one))

def encode (p : Words E m) : Selections E m :=
  let x := places E p.val .zero
  let y := places E p.val .one
  have hx : x ∈ E.powersetCard (m .zero) :=
    Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
      (card_places _ _ _).trans (p.property.2 _)⟩
  have hy : y ∈ (E \ x).powersetCard (m .one) := by
    refine Finset.mem_powersetCard.mpr ⟨?_, (card_places _ _ _).trans (p.property.2 _)⟩
    intro a ha
    obtain ⟨m,e⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_sdiff.mpr ⟨m,by simp [x,places,e]⟩
  ⟨⟨x,hx⟩,⟨y,hy⟩⟩

theorem encode_inj : Function.Injective (encode (E:=E) (m:=m)) := by
  intro p q h
  have x : places E p.val .zero = places E q.val .zero :=
    congrArg (fun z => z.1.val) h
  have y : places E p.val .one = places E q.val .one :=
    congrArg (fun z => z.2.val) h
  apply Subtype.ext
  funext a
  by_cases m : a ∈ E
  · have h0 : p.val a = .zero ↔ q.val a = .zero := by
      simpa [places,m] using (show a ∈ places E p.val .zero ↔ a ∈ places E q.val .zero by rw [x])
    have h1 : p.val a = .one ↔ q.val a = .one := by
      simpa [places,m] using (show a ∈ places E p.val .one ↔ a ∈ places E q.val .one by rw [y])
    cases e : p.val a <;> cases f : q.val a <;> simp [e,f] at *
  · exact (p.property.1 a m).trans (q.property.1 a m).symm

theorem encode_surj (size : E.card = total m) : Function.Surjective (encode (E:=E) (m:=m)) := by
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  have ⟨sx,cx⟩ := Finset.mem_powersetCard.mp hx
  have ⟨sy,cy⟩ := Finset.mem_powersetCard.mp hy
  let w : Word r := fun a => if a ∈ E then
    (if a ∈ x then .zero else if a ∈ y then .one else .two) else .zero
  have aux (a) : a ∈ y → a ∈ E ∧ a ∉ x := fun h => Finset.mem_sdiff.mp (sy h)
  have px : places E w .zero = x := by
    ext a
    have := @sx a
    by_cases he : a ∈ E <;> by_cases hh : a ∈ x <;> by_cases hj : a ∈ y <;>
      simp [places,w,he,hh,hj] <;> tauto
  have py : places E w .one = y := by
    ext a
    have := aux a
    by_cases he : a ∈ E <;> by_cases hh : a ∈ x <;> by_cases hj : a ∈ y <;>
      simp [places,w,he,hh,hj] <;> tauto
  have pt : places E w .two = (E \ x) \ y := by
    ext a
    by_cases he : a ∈ E <;> by_cases hh : a ∈ x <;> by_cases hj : a ∈ y <;>
      simp [places,w,he,hh,hj]
  have hv : Fits E m w := by
    refine ⟨fun a h => by simp [w,h],?_⟩
    intro j
    rw [← card_places]
    cases j
    · rw [px,cx]
    · rw [py,cy]
    · rw [pt,Finset.card_sdiff_of_subset sy,Finset.card_sdiff_of_subset sx,cx,cy,size]
      unfold total
      omega
  refine ⟨⟨w,hv⟩,?_⟩
  refine Sigma.ext ?_ ?_
  · exact Subtype.ext px
  apply (Subtype.heq_iff_coe_eq ?_).mpr
  · exact py
  · simp [encode,px]


theorem word_count (size : E.card = total m) :
    Fintype.card (Words E m) * fact m = E.card.factorial := by
  have bij := Equiv.ofBijective encode ⟨encode_inj,encode_surj size⟩
  rw [Fintype.card_congr bij]
  unfold Selections
  rw [Fintype.card_sigma]
  have term (x : ↥(E.powersetCard (m .zero))) :
      Fintype.card ↥((E \ x.val).powersetCard (m .one)) =
      (E.card - m .zero).choose (m .one) := by
    obtain ⟨s,c⟩ := Finset.mem_powersetCard.mp x.property
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_sdiff_of_subset s,c]
  simp only [term,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_coe,
    Finset.card_powersetCard]
  exact choose_three _ _ _ _ size.symm

theorem site_ext {p q : Sites E m} (h : ∀ e ∈ E, p.2.val e = q.2.val e) : p = q := by
  obtain ⟨i,w⟩ := p
  obtain ⟨j,v⟩ := q
  have he : w.val = v.val := by
    funext e
    by_cases h1 : e ∈ E
    · exact h e h1
    · rw [w.property.1 e h1,v.property.1 e h1]
  have hi : i = j := by
    have c := w.property.2 (letter i)
    rw [he,v.property.2] at c
    by_contra ne
    simp [extra,letter_inj.ne (Ne.symm ne)] at c
  subst j
  rw [show w = v from Subtype.ext he]

def completeGrid (E : Finset (Coord r)) (m : Counts) : Grid r (Sites E m) where
  coords := E.toList
  nodup := E.nodup_toList
  word p := p.2.val
  layer p := p.1
  diff := by
    intro p q ne
    by_contra! h
    exact ne (site_ext fun e he => h e (by simpa using he))
  equalCounts := by
    intro p q h j
    rw [p.2.property.2,q.2.property.2,h]

theorem complete_profile (E : Finset (Coord r)) (m : Counts) : Profile (completeGrid E m) :=
  ⟨m,fun p j => p.2.property.2 j⟩

end UnitDistance.Full
