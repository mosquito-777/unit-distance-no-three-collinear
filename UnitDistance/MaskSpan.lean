import UnitDistance.OriginalSizes

/-! Linear constraints on the rational span of all nine-bit masks.
A weight can be any function of the indicated group, including its indicator. -/
noncomputable section
namespace UnitDistance.SpanModel
open Model Model.Spec Construction
variable {r : ℕ} {I : Type} {G : Grid r I}

abbrev W (r : ℕ) (I : Type) := I → Label r → ℚ
abbrev Form (r : ℕ) (I : Type) := W r I →ₗ[ℚ] ℚ

def atBit (p : I) (k : Label r) : Form r I where
  toFun w := w p k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def classSum (p : I) (i : Layer) : Form r I :=
  ∑ k, if (tags r).cls k = i then atBit p k else 0

theorem class_eval (w : W r I) (p : I) (i : Layer) :
    classSum p i w = ∑ k, if (tags r).cls k = i then w p k else 0 := by
  rw [classSum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  split <;> rfl

variable [Fintype I]

def collect (G : Grid r I) (i : Layer) (f : I → ℚ) (g : I → Form r I) : Form r I :=
  ∑ p, if G.layer p = i then f p • g p else 0

theorem collect_eval (i : Layer) (f : I → ℚ) (g : I → Form r I) (w : W r I) :
    collect G i f g w = ∑ p, if G.layer p = i then f p * g p w else 0 := by
  rw [collect,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  split <;> rfl

def letterSum (G : Grid r I) (i : Layer) (f : I → ℚ) :=
  collect G i f (fun p => classSum p .first)
def labelSum (G : Grid r I) (k : Label r) (i : Layer) (f : I → ℚ) :=
  collect G i f (fun p => atBit p k)

def ByLetter (G : Grid r I) (j : Letter) (f : I → ℚ) : Prop :=
  ∀ p q, (∀ e ∈ G.coords, G.word p e = j ↔ G.word q e = j) → f p = f q

def Outside (G : Grid r I) (k : Label r) (f : I → ℚ) : Prop :=
  ∀ p q, (∀ e ∈ G.coords, k ≠ (tags r).tag e ((tags r).cls k) →
    G.word p e = G.word q e) → f p = f q

variable [DecidableEq I]

def mask (l : Line G) : W r I := fun p k =>
  if p = l.site (G.layer p) ∧ k = (tags r).tag l.e ((tags r).cls k) then 1 else 0

def H (G : Grid r I) := Submodule.span ℚ (Set.range (mask (G:=G)))

omit [Fintype I] in
theorem mask_mem (l : Line G) : mask l ∈ H G := Submodule.subset_span ⟨l,rfl⟩

omit [Fintype I] in
theorem mask_class (l : Line G) (p : I) (i : Layer) :
    classSum p i (mask l) = if p = l.site (G.layer p) then 1 else 0 := by
  rw [class_eval,Finset.sum_eq_single ((tags r).tag l.e i)]
  · simp [mask,Tags.belongs]
  · intro k _ hk
    by_cases h : (tags r).cls k = i
    · simp [mask,h,hk]
    · simp [h]
  · simp

theorem mask_letters (l : Line G) (i : Layer) (f : I → ℚ) :
    letterSum G i f (mask l) = f (l.site i) := by
  rw [letterSum,collect_eval,Finset.sum_eq_single (l.site i)]
  · simp [mask_class,l.layer]
  · intro p _ hp
    by_cases he : G.layer p = i <;> simp [he,mask_class,hp]
  · simp

theorem mask_labels (l : Line G) (k : Label r) (i : Layer) (f : I → ℚ) :
    labelSum G k i f (mask l) =
      if k = (tags r).tag l.e ((tags r).cls k) then f (l.site i) else 0 := by
  rw [labelSum,collect_eval,Finset.sum_eq_single (l.site i)]
  · simp [atBit,mask,l.layer]
  · intro p _ hp
    by_cases he : G.layer p = i <;> simp [he,atBit,mask,hp]
  · simp

variable {w : W r I}
omit [Fintype I] in
theorem class_sums (hw : w ∈ H G) (p : I) (i j : Layer) :
    classSum p i w = classSum p j w := by
  refine LinearMap.eqOn_span ?_ hw
  rintro _ ⟨l,rfl⟩
  rw [mask_class,mask_class]

theorem layer_sums (hw : w ∈ H G) (i j : Layer) :
    letterSum G i (fun _ => 1) w = letterSum G j (fun _ => 1) w := by
  refine LinearMap.eqOn_span ?_ hw
  rintro _ ⟨l,rfl⟩
  rw [mask_letters,mask_letters]

theorem letter_sums (hw : w ∈ H G) (i j : Layer) (x : Letter)
    (hi : letter i ≠ x) (hj : letter j ≠ x) {f : I → ℚ} (hf : ByLetter G x f) :
    letterSum G i f w = letterSum G j f w := by
  refine LinearMap.eqOn_span ?_ hw
  rintro _ ⟨l,rfl⟩
  rw [mask_letters,mask_letters]
  apply hf
  intro e he
  by_cases h : e = l.e
  · have fill (s) : G.word (l.site s) l.e = letter s := by
      cases s
      · exact l.fill.1
      · exact l.fill.2.1
      · exact l.fill.2.2
    rw [h,fill,fill]
    exact iff_of_false hi hj
  · rw [l.outside i j e he h]

theorem label_sums (hw : w ∈ H G) (k : Label r) (i j : Layer)
    {f : I → ℚ} (hf : Outside G k f) : labelSum G k i f w = labelSum G k j f w := by
  refine LinearMap.eqOn_span ?_ hw
  rintro _ ⟨l,rfl⟩
  rw [mask_labels,mask_labels]
  split
  · rename_i hk
    apply hf
    intro e he ne
    exact l.outside i j e he (fun h => ne (h.symm ▸ hk))
  · rfl

end UnitDistance.SpanModel
