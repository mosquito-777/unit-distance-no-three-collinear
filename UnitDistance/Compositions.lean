import UnitDistance.Count

/-! A concrete site type, uniform composition (k,k,k) off the wildcard.
Counting incidences of sites with a distinguished occurrence of their
extra letter requires no multinomial identities. -/
noncomputable section
namespace UnitDistance

instance : Fintype Letter := Fintype.ofList [.zero,.one,.two] (by intro i; cases i <;> simp)
theorem letter_card : Fintype.card Letter = 3 := by decide

namespace Construction
open Model Enumeration Plane

def letter : Layer → Letter
  | .first => .zero
  | .second => .one
  | .third => .two

theorem letter_inj : Function.Injective letter := by
  intro i j; cases i <;> cases j <;> simp [letter]

variable {r : ℕ}
def index (e : Coord r) : Fin r × Fin r :=
  (⟨e.i-1,by have := e.lo; have := e.mid; omega⟩,
   ⟨e.j-(r+1),by have := e.high; have := e.hi; omega⟩)

theorem index_inj : Function.Injective (index (r:=r)) := by
  intro a b h
  have u := congrArg (fun x : Fin r × Fin r => x.1.val) h
  have v := congrArg (fun x : Fin r × Fin r => x.2.val) h
  cases a; cases b
  simp only [index,Coord.mk.injEq] at *
  constructor <;> omega

instance : Fintype (Coord r) := Fintype.ofInjective index index_inj

abbrev Word (r : ℕ) := Coord r → Letter
def Valid (E : Finset (Coord r)) (k : ℕ) (p : Layer × Word r) : Prop :=
  (∀ e, e ∉ E → p.2 e = .zero) ∧
  ∀ j, (E.toList.map p.2).count j = k + if letter p.1 = j then 1 else 0

open scoped Classical
abbrev Site (E : Finset (Coord r)) (k : ℕ) := {p // Valid E k p}

variable (E : Finset (Coord r)) (k : ℕ)
def grid : Grid r (Site E k) where
  coords := E.toList
  nodup := E.nodup_toList
  word p := p.val.2
  layer p := p.val.1
  diff := by
    intro p q h
    by_contra! hn
    have he : p.val.2 = q.val.2 := by
      funext e
      by_cases m : e ∈ E
      · exact hn _ (by simpa using m)
      · rw [p.property.1 e m,q.property.1 e m]
    apply h; apply Subtype.ext; apply Prod.ext _ he
    have hk := p.property.2 (letter p.val.1)
    rw [he,q.property.2] at hk
    by_contra ne
    simp [Ne.symm (letter_inj.ne ne)] at hk
  equalCounts := by
    intro p q h j
    rw [p.property.2,q.property.2,h]

def occ (p : Site E k) : Finset (Coord r) :=
  E.filter (fun e => p.val.2 e = letter p.val.1)

theorem occ_count (p : Site E k) : (occ E k p).card = k+1 := by
  have h := p.property.2 (letter p.val.1)
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.Nodup.filter _ E.nodup_toList),
    List.toFinset_filter,Finset.toList_toFinset] at h
  simpa [occ,Function.comp_def] using h

abbrev Inc := Σ p : Site E k, ↥(occ E k p)

theorem inc_count : Fintype.card (Inc E k) = Fintype.card (Site E k)*(k+1) := by
  unfold Inc
  rw [Fintype.card_sigma]
  simp [Fintype.card_coe,occ_count]

variable {E k}

theorem choice_mem (a : Inc E k) : a.2.val ∈ E ∧ a.1.val.2 a.2.val = letter a.1.val.1 :=
  Finset.mem_filter.mp a.2.property

def fill (a : Inc E k) (i : Layer) : Site E k := by
  let w := a.1.val.2
  let e := a.2.val
  let v := Function.update w e (letter i)
  have mem : e ∈ E := (choice_mem a).1
  refine ⟨(i,v),?_,?_⟩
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
    have h : (E.toList.map w).count j = k + if letter a.1.val.1 = j then 1 else 0 :=
      a.1.property.2 j
    have we : w e = letter a.1.val.1 := (choice_mem a).2
    rw [(pe.map w).count_eq,List.map_cons,List.count_cons,we] at h
    simp only [beq_iff_eq] at h
    have tail := Nat.add_right_cancel h
    change (E.toList.map v).count j = k + if letter i = j then 1 else 0
    rw [(pe.map v).count_eq,List.map_cons,same,List.count_cons,tail,
      show v e = letter i from Function.update_self _ _ _]
    simp only [beq_iff_eq]

theorem recover (a : Inc E k) : fill a a.1.val.1 = a.1 := by
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · rfl
  change Function.update a.1.val.2 a.2.val (letter a.1.val.1) = _
  rw [← (choice_mem a).2, Function.update_eq_self]

def make (a : Inc E k) : Line (grid E k) where
  e := a.2.val
  mem := by simpa [grid] using (choice_mem a).1
  site := fill a
  layer := fun _ => rfl
  outside := by
    intro i j f _ ne
    change Function.update a.1.val.2 a.2.val (letter i) f =
      Function.update a.1.val.2 a.2.val (letter j) f
    rw [Function.update_of_ne ne,Function.update_of_ne ne]
  fill := by simp [grid,fill,Function.update_self,letter]

variable (E k)
def family : Finset (Line (grid E k)) := Finset.univ.image make

theorem incidence : Fintype.card (Site E k)*(k+1) ≤ (family E k).card * 3 := by
  let f : Inc E k → ↥(family E k) × Layer := fun a =>
    (⟨make a,Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩⟩,a.1.val.1)
  have hf : Function.Injective f := by
    intro a b h
    have el : make a = make b := congrArg (fun t => t.1.val) h
    have ei : a.1.val.1 = b.1.val.1 := congrArg Prod.snd h
    have ep : a.1 = b.1 := by
      calc
        _ = (make a).site a.1.val.1 := (recover a).symm
        _ = (make b).site b.1.val.1 := by rw [el,ei]
        _ = _ := recover b
    have ew : a.2.val = b.2.val := congrArg Line.e el
    rcases a with ⟨u,x⟩
    rcases b with ⟨v,y⟩
    change u = v at ep
    subst v
    rw [show x = y from Subtype.ext ew]
  simpa only [inc_count,Fintype.card_prod,Fintype.card_coe,layer_card] using
    Fintype.card_le_of_injective f hf

theorem composition_bound :
    ∃ s : Finset Point, s.card = 2^(M r (Site E k)) ∧ General s ∧
      Fintype.card (Site E k)*(k+1)*2^(M r (Site E k)-9) ≤ 3 * edges s := by
  obtain ⟨s,hs,hg,he⟩ := cube_bound (fun l : ↥(family E k) => l.val) Subtype.val_injective
  rw [Fintype.card_coe] at he
  refine ⟨s,hs,hg,?_⟩
  calc
    _ ≤ ((family E k).card*3)*2^(M r (Site E k)-9) := Nat.mul_le_mul_right _ (incidence E k)
    _ = 3*((family E k).card*2^(M r (Site E k)-9)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

end Construction
end UnitDistance
