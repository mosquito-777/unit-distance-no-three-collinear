import UnitDistance.Plane

/-! Exact count of the prescribed edges. Free bits give the endpoints
of a line edge. The two orientations are distinguished by their initial
value at any of the nine changed bits. -/
noncomputable section
namespace UnitDistance
open Model Model.Spec Plane
instance : Fintype Layer := Fintype.ofList [.first,.second,.third] (by intro i; cases i <;> simp)
theorem layer_card : Fintype.card Layer = 3 := by decide

namespace Enumeration
variable {I J : Type} {r : ℕ} [DecidableEq I] {G : Grid r I}

def On (l : Line G) (x : I × Label r) :=
  x.1 = l.site (G.layer x.1) ∧ x.2 = (tags r).tag l.e ((tags r).cls x.2)
instance (l : Line G) (x) : Decidable (On l x) := by unfold On; infer_instance

def slot (l : Line G) (i j : Layer) := (l.site i,(tags r).tag l.e j)
omit [DecidableEq I] in
theorem in_slot (l : Line G) (i j) : On l (slot l i j) := by
  simp [On,slot,l.layer,Tags.belongs]

def slots (l : Line G) : (Layer × Layer) ≃ {x // On l x} where
  toFun ij := ⟨slot l ij.1 ij.2,in_slot _ _ _⟩
  invFun x := (G.layer x.val.1,(tags r).cls x.val.2)
  left_inv := by intro x; simp [slot,l.layer,Tags.belongs]
  right_inv := by intro x; exact Subtype.ext (Prod.ext x.property.1.symm x.property.2.symm)

abbrev Free (l : Line G) := {x // ¬ On l x}
abbrev Bits (l : Line G) := Free l → Bool

def endpoint (l : Line G) (f : Bits l) (v : Bool) : Vertex r I :=
  fun p k => if h : On l (p,k) then v else f ⟨(p,k),h⟩

theorem endpoint_mask (l : Line G) (f : Bits l) :
    l.Mask (tags r) (endpoint l f false) (endpoint l f true) := by
  intro p k
  change _ = if On l (p,k) then 1 else 0
  by_cases h : On l (p,k) <;> simp [endpoint,diffBit,h,bit]

theorem changes (l : Line G) (f : Bits l) (v : Bool) (x : I × Label r) :
    endpoint l f v x.1 x.2 ≠ endpoint l f (!v) x.1 x.2 ↔ On l x := by
  rcases x with ⟨p,k⟩
  by_cases h : On l (p,k) <;> simp [endpoint,h]

omit [DecidableEq I] in
theorem line_eq {l m : Line G} (he : l.site = m.site) : l = m := by
  have hw : l.e = m.e := by
    by_contra ne
    have same := m.outside .first .second l.e l.mem ne
    rw [← he,l.fill.1,l.fill.2.1] at same
    contradiction
  cases l; cases m
  cases hw; cases he
  rfl

abbrev Samples (L : J → Line G) := Σ j, Bits (L j)

def pair (L : J → Line G) (s : Samples L × Bool) : Vertex r I × Vertex r I :=
  (endpoint (L s.1.1) s.1.2 s.2,endpoint (L s.1.1) s.1.2 (!s.2))

theorem pair_inj (L : J → Line G) (hL : Function.Injective L) : Function.Injective (pair L) := by
  rintro ⟨⟨i,f⟩,v⟩ ⟨⟨j,g⟩,w⟩ eq
  have e1 : endpoint (L i) f v = endpoint (L j) g w := congrArg Prod.fst eq
  have e2 : endpoint (L i) f (!v) = endpoint (L j) g (!w) := congrArg Prod.snd eq
  have he (x) : On (L i) x ↔ On (L j) x := by
    rw [← changes (L i) f v,← changes (L j) g w,e1,e2]
  have hij : i = j := by
    apply hL; apply line_eq; funext u
    have h := ((he _).mp (in_slot (L i) u .first)).1
    simpa only [slot,(L i).layer] using h
  subst j
  have ev : v = w := by
    let x := slot (L i) .first .first
    have hx : On (L i) (x.1,x.2) := in_slot (L i) .first .first
    simpa only [endpoint,dif_pos hx] using congrFun (congrFun e1 x.1) x.2
  subst w
  have ef : f = g := by
    funext x
    rcases x with ⟨⟨p,k⟩,h⟩
    simpa only [endpoint,dif_neg h] using congrFun (congrFun e1 p) k
  subst g
  rfl

def M (r : ℕ) (I : Type) [Fintype I] := Fintype.card I * (4*r-1)

variable [Fintype I] [Fintype J]

theorem sample_count (L : J → Line G) :
    Fintype.card (Samples L) = Fintype.card J * 2^(M r I-9) := by
  have card (l : Line G) : Fintype.card (Bits l) = 2^(M r I-9) := by
    have K : Fintype.card {x // On l x} = 9 := by
      rw [← Fintype.card_congr (slots l),Fintype.card_prod,layer_card]
    unfold Bits Free
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype_compl,K,
      Fintype.card_prod,Fintype.card_fin,M]
  unfold Samples
  rw [Fintype.card_sigma]
  simp [card]

theorem vertex_count : Fintype.card (Vertex r I) = 2 ^ M r I := by
  simp only [Vertex,Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Label,M]
  rw [← pow_mul,Nat.mul_comm (4*r-1)]

theorem cube_bound (L : J → Line G) (hL : Function.Injective L) :
    ∃ s : Finset Point, s.card = 2^(M r I) ∧ General s ∧
      Fintype.card J * 2^(M r I-9) ≤ edges s := by
  obtain ⟨q,hq,hu⟩ := rational_cube G
  have h (s : Samples L × Bool) : dist2 (q (pair L s).1) (q (pair L s).2) = 1 := by
    rcases s with ⟨⟨i,f⟩,v⟩
    have e := hu _ _ ⟨L i,endpoint_mask _ f⟩
    cases v
    · exact e
    · change dist2 (q (endpoint (L i) f true)) (q (endpoint (L i) f false)) = 1
      rw [← e]
      unfold dist2
      ring
  obtain ⟨s,hs,g,b⟩ := count_image hq _ (pair_inj L hL) h
  rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_div_cancel _ (by decide),sample_count] at b
  exact ⟨s,hs.trans vertex_count,g,b⟩

end Enumeration
end UnitDistance
