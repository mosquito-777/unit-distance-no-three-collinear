import UnitDistance.LinearModel

noncomputable section
namespace UnitDistance.SpanModel
open Model Model.Spec Enumeration
variable {r : ℕ} {I : Type} {G : Grid r I} {a b c : Vertex r I}

theorem cross_zero {v x y : Vec K} (hx : onLine v x) (hy : onLine v y) :
    wedge x y = 0 := by
  obtain ⟨a,h1,h2⟩ := hx
  obtain ⟨b,h3,h4⟩ := hy
  rw [wedge,h1,h2,h3,h4];ring

theorem recenter {v x y : Vec K} (ax : active x) (hx : onLine v x) (hy : onLine v y) :
    onLine x y := onLineOfWedge ax (cross_zero hx hy)

theorem self_line (x : Vec K) : onLine x x := ⟨1, by simp⟩

def NoDirection (f g : Data I) : Prop :=
  ∀ v, ¬ ∀ p, onLine v (xy f g p) ∧ onLine v (yy f g p)

theorem no_common_direction (S : Scheme r I (Label r)) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    NoDirection (S.delta a b) (S.delta a c) := by
  intro v all
  obtain ⟨p,hp⟩ := Function.ne_iff.mp ba
  have ax := (S.moves_iff a b c p).mp (Or.inl hp)
  have h := cross_zero (all p).1 (all p).2
  have cross : (S.delta a b).X p * (S.delta a c).Y p -
      (S.delta a c).X p * (S.delta a b).Y p = 0 := by
    simp only [wedge,xy,yy] at h
    linear_combination h
  have link (j : I) : ∃ k : K, (S.delta a b).X j = k * (S.delta a b).X p ∧
      (S.delta a c).X j = k * (S.delta a c).X p := recenter ax (all p).1 (all j).1
  rcases S.A.binary (a p) (b p) (c p) cross with e|e|e
  · exact hp e
  · apply ca
    funext j
    obtain ⟨k,_,z⟩ := link j
    exact (S.X_zero a c j).mp (by rw [z,(S.X_zero a c p).mpr e,mul_zero])
  · apply cb
    funext j
    obtain ⟨k,u,w⟩ := link j
    dsimp only [Scheme.delta] at u w
    rw [e] at u
    exact S.A.sx_inj (sub_left_inj.mp (w.trans u.symm))

variable [DecidableEq I]

def InCoset (G : Grid r I) (a b : Vertex r I) : Prop := binaryArray b - binaryArray a ∈ H G

theorem mask_difference {l : Line G} (h : l.Mask (tags r) a b) :
    binaryArray b - binaryArray a = mask l := by
  funext p k
  apply Rat.cast_injective (α:=K)
  rw [diff_cast,h p k]
  unfold mask
  split <;> simp

theorem Adj_coset [Fintype I] (h : Adj G a b) : InCoset G a b := by
  obtain ⟨l,hl⟩ := h
  unfold InCoset
  rw [mask_difference hl]
  exact mask_mem _

variable [Fintype I]

theorem mask_product (l : Line G) (s t : R) :
    repMap G (mask l) s t * l.threeDen s = normal G s t * l.threeDen t := by
  let f : Bits l := fun _ => false
  have h := endpoint_mask l f
  rw [← mask_difference h,bit_difference]
  exact h.product s t

omit [DecidableEq I] in
theorem group_cast (G : Grid r I) (a b : Vertex r I) (k : Label r) (i : Layer) (f : I → ℚ) :
    (labelSum G k i f (binaryArray b - binaryArray a) : K) =
      groupSum G a b k i (fun p => (f p : K)) := by
  rw [labelSum,collect_eval,Rat.cast_sum,groupSum]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rw [Rat.cast_mul]
    exact congrArg ((f p:K) * ·) (diff_cast a b p k)
  · simp

omit [DecidableEq I] in
theorem layer_cast (G : Grid r I) (a b : Vertex r I) (i : Layer) :
    (letterSum G i (fun _ => 1) (binaryArray b - binaryArray a) : K) =
      ∑ p, if G.layer p = i then (layout G).N (b p) - (layout G).N (a p) else 0 := by
  rw [letterSum,collect_eval,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp [class_cast,layout,design]

theorem same_of_coset (h : InCoset G a b) : Same G a b := by
  constructor
  · intro p i
    have e := congrArg (fun t : ℚ => (t : K)) (class_sums h p i .first)
    dsimp only at e
    rw [class_eval,Rat.cast_sum,map_sub,Rat.cast_sub,class_cast,class_cast] at e
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro k _
    split
    · exact (diff_cast a b p k).symm
    · simp
  · intro i
    have e := congrArg (fun t : ℚ => (t : K)) (layer_sums h i .first)
    dsimp only at e
    rw [layer_cast,map_sub,Rat.cast_sub,total_cast,total_cast] at e
    exact e
  · intro k i j
    have e := congrArg (fun t : ℚ => (t : K))
      (label_sums h k i j (f:=fun _ => 1) (fun _ _ _ => rfl))
    simpa only [group_cast,Rat.cast_one] using e
  · intro k i j e he ne x
    let f (p : I) : ℚ := if G.word p e = x then 1 else 0
    have hf : Outside G k f := by
      intro p q u
      unfold f
      rw [u e he ne]
    have t := congrArg (fun v : ℚ => (v : K)) (label_sums h k i j hf)
    dsimp only at t
    rw [group_cast,group_cast] at t
    have cx : (fun p => (f p : K)) = (fun p => if G.word p e = x then (1:K) else 0) := by
      funext p; unfold f; split <;> simp
    rw [cx] at t
    exact t

theorem coset_exclusion (ab : InCoset G a b) (ac : InCoset G a c)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    ∃ s t, repMap G (binaryArray b-binaryArray a) s t * repMap G (binaryArray c-binaryArray a) t s -
      repMap G (binaryArray c-binaryArray a) s t * repMap G (binaryArray b-binaryArray a) t s ≠ 0 := by
  simp only [bit_difference]
  exact mask_class_exclusion (same_of_coset ab) (same_of_coset ac) ba ca cb

end UnitDistance.SpanModel
