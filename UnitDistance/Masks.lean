import UnitDistance.Exclusion

/-! A line through three layers gives a nine-bit mask.  Its endpoints
satisfy every constraint used in the exclusion theorem. -/
noncomputable section
namespace UnitDistance.Model
variable {r : ℕ} {I L : Type} [Fintype I] [Fintype L]

def mass (D : Tags r L) (a : L → Bool) (i : Layer) :=
  ∑ k, if D.cls k = i then bit (a k) else 0

def design (G : Grid r I) (A : Labels L) (D : Tags r L) : Scheme r I L :=
  ⟨G,A, fun a => mass D a .first, fun a =>
    ∑ p, if G.layer p = .first then mass D (a p) .first else 0⟩

structure Line (G : Grid r I) where
  e : Coord r
  mem : e ∈ G.coords
  site : Layer → I
  layer : ∀ i, G.layer (site i) = i
  outside : ∀ i j f, f ∈ G.coords → f ≠ e → G.word (site i) f = G.word (site j) f
  fill : G.word (site .first) e = .zero ∧ G.word (site .second) e = .one ∧
    G.word (site .third) e = .two

variable {G : Grid r I} {D : Tags r L} {A : Labels L} {a b : Cube I L}

namespace Line
variable [DecidableEq I] [DecidableEq L]

def Mask (l : Line G) (D : Tags r L) (a b : Cube I L) : Prop :=
  ∀ p k, diffBit a b p k =
    if p = l.site (G.layer p) ∧ k = D.tag l.e (D.cls k) then 1 else 0

variable {l : Line G}

omit [Fintype I] in
theorem Mask.mass_diff (m : l.Mask D a b) (p : I) (i : Layer) :
    mass D (b p) i - mass D (a p) i =
      if p = l.site (G.layer p) then 1 else 0 := by
  unfold mass
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (D.tag l.e i)]
  · simpa only [D.belongs, if_true, and_true] using m p (D.tag l.e i)
  · intro k _ hk
    by_cases h : D.cls k = i
    · have H := m p k
      simp only [h,hk, and_false, if_false] at H
      simpa only [if_pos h] using H
    · simp [h]
  · simp

theorem Mask.layer_diff (m : l.Mask D a b) (i : Layer) :
    (∑ p, if G.layer p = i then mass D (b p) .first - mass D (a p) .first else 0) = 1 := by
  rw [Finset.sum_eq_single (l.site i)]
  · simp [l.layer, m.mass_diff]
  · intro p _ hp
    by_cases he : G.layer p = i
    · simp [he,m.mass_diff,hp]
    · simp [he]
  · simp

omit [Fintype L] in
theorem Mask.group (m : l.Mask D a b) (k : L) (i : Layer) (f : I → K) :
    groupSum G a b k i f = if k = D.tag l.e (D.cls k) then f (l.site i) else 0 := by
  unfold groupSum
  rw [Finset.sum_eq_single (l.site i)]
  · simp [l.layer,show ∀ p k, diffBit a b p k =
      if p = l.site (G.layer p) ∧ k = D.tag l.e (D.cls k) then 1 else 0 from m]
  · intro p _ hp
    by_cases he : G.layer p = i
    · simp [he, m p, hp]
    · simp [he]
  · simp

theorem Mask.balanced (m : l.Mask D a b) (A : Labels L) :
    Balanced (design G A D) D a b := by
  constructor
  · intro p i
    change _ = mass D _ _ - mass D _ _
    rw [m.mass_diff, ← m.mass_diff p i]
    unfold mass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : D.cls k = i <;> simp [h,diffBit]
  · intro i
    dsimp only [design]
    rw [m.layer_diff, ← Finset.sum_sub_distrib, ← m.layer_diff .first]
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp
  · intro k i j
    dsimp only [design]
    rw [m.group,m.group]
  · intro k i j e hem ho w
    dsimp only [design]
    rw [m.group,m.group]
    split
    · rename_i hk
      have ne : e ≠ l.e := by rintro rfl; exact ho hk
      rw [l.outside i j e hem ne]
    · rfl

end Line


namespace Balanced
variable {S : Scheme r I L}

theorem refl (S : Scheme r I L) (D : Tags r L) (a : Cube I L) : Balanced S D a a := by
  constructor <;> intros <;> simp [groupSum, diffBit]

theorem sub {c : Cube I L} (h : Balanced S D a b) (g : Balanced S D a c) :
    Balanced S D b c := by
  have step (p k) : diffBit b c p k = diffBit a c p k - diffBit a b p k := by
    unfold diffBit; ring
  have subg (k i f) : groupSum S.G b c k i f =
      groupSum S.G a c k i f - groupSum S.G a b k i f := by
    unfold groupSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp [step,mul_sub]
  constructor
  · intro p i
    rw [show S.N (c p) - S.N (b p) = (S.N (c p) - S.N (a p)) -
        (S.N (b p) - S.N (a p)) by ring, ← g.classes p i, ← h.classes p i,
        ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp [step]
  · intro i
    rw [show S.T c - S.T b = (S.T c - S.T a) - (S.T b - S.T a) by ring,
        ← g.layers i, ← h.layers i, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split <;> ring
  · intro k i j
    rw [subg,subg,g.labels k i j,h.labels k i j]
  · intro k i j e he ne w
    dsimp only
    rw [subg,subg,g.outside k i j e he ne w,h.outside k i j e he ne w]

theorem symm (h : Balanced S D a b) : Balanced S D b a := h.sub (refl _ _ _)
theorem trans {c : Cube I L} (h : Balanced S D a b) (g : Balanced S D b c) :
    Balanced S D a c := h.symm.sub g

end Balanced

def partition (S : Scheme r I L) (D : Tags r L) : Setoid (Cube I L) where
  r := Balanced S D
  iseqv := ⟨Balanced.refl S D, fun h => h.symm, fun h g => h.trans g⟩

variable [DecidableEq I]
theorem mask_class_exclusion {S : Scheme r I L} {c : Cube I L}
    (hab : Balanced S D a b) (hac : Balanced S D a c)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    ∃ s t : R, S.edge a b s t * S.edge a c t s - S.edge a c s t * S.edge a b t s ≠ 0 := by
  by_contra! all
  exact exclude hab hac (hab.sub hac) ba ca cb all

end UnitDistance.Model
