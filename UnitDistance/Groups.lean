import UnitDistance.Triple

/-! Combinatorial part of the exclusion.  A scalar difference with no
changes in some layer cannot have just one or two changes in each layer.
This lets us apply the algebraic root bound without choosing directions. -/

noncomputable section
namespace UnitDistance

deriving instance DecidableEq for Layer

namespace Model
variable {I L : Type} {r : ℕ}

structure Tags (r : ℕ) (L : Type) where
  cls : L → Layer
  tag : Coord r → Layer → L
  belongs : ∀ e i, cls (tag e i) = i
  unique : Function.Injective tag

def bit (b : Bool) : K := if b then 1 else 0
theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

def diffBit (a b : Cube I L) (p : I) (k : L) : K := bit (b p k) - bit (a p k)

theorem diff_zero {a b : Cube I L} {p : I} {k : L} :
    diffBit a b p k = 0 ↔ b p k = a p k := sub_eq_zero.trans bit_inj.eq_iff

theorem changed {a b : Cube I L} {p : I} (h : b p ≠ a p) :
    ∃ k, diffBit a b p k ≠ 0 := by
  by_contra! H
  exact h (funext fun k => diff_zero.mp (H k))

theorem Grid.far (G : Grid r I) {p q : I} (he : G.layer p = G.layer q)
    {e : Coord r} (hem : e ∈ G.coords) (hd : G.word p e ≠ G.word q e) :
    ∃ f ∈ G.coords, f ≠ e ∧ G.word p f ≠ G.word q f := by
  by_contra! h
  have hw : (G.coords.erase e).map (G.word p) = (G.coords.erase e).map (G.word q) := by
    apply List.map_congr_left
    intro f hf
    exact h f (List.mem_of_mem_erase hf) (fun heq => G.nodup.not_mem_erase (heq ▸ hf))
  have eq := G.equalCounts he (G.word p e)
  have per := List.perm_cons_erase hem
  rw [(per.map (G.word p)).count_eq, (per.map (G.word q)).count_eq,
      List.map_cons, List.map_cons, hw] at eq
  simp [Ne.symm hd] at eq

variable [Fintype I] [Fintype L]

def groupSum (G : Grid r I) (a b : Cube I L) (k : L) (i : Layer) (f : I → K) :=
  ∑ p, if G.layer p = i then f p * diffBit a b p k else 0

/-- Only the class sums, layer sums and label sums of section 2 are used.
A label sum tests either a whole layer or just one letter at an outside
coordinate, a consequence of the full grouping in the paper. -/
structure Balanced (S : Scheme r I L) (D : Tags r L) (a b : Cube I L) : Prop where
  classes : ∀ p i, (∑ k, if D.cls k = i then diffBit a b p k else 0) =
    S.N (b p) - S.N (a p)
  layers : ∀ i, (∑ p, if S.G.layer p = i then S.N (b p) - S.N (a p) else 0) =
    S.T b - S.T a
  labels : ∀ k i j, groupSum S.G a b k i (fun _ => 1) = groupSum S.G a b k j (fun _ => 1)
  outside : ∀ k i j e, e ∈ S.G.coords → k ≠ D.tag e (D.cls k) → ∀ l,
    let f := fun p => if S.G.word p e = l then (1:K) else 0
    groupSum S.G a b k i f = groupSum S.G a b k j f

namespace Balanced
variable {S : Scheme r I L} {D : Tags r L} {a b : Cube I L}

theorem total (h : Balanced S D a b) {i} (e : Agrees S.G i a b) :
    S.T b = S.T a := by
  apply sub_eq_zero.mp
  rw [← h.layers i]
  apply Finset.sum_eq_zero
  intro p _
  split
  · rename_i hp; rw [e p hp, sub_self]
  · rfl

/-- If all changes are confined to the three labels of e, all three
must change. The class sums force this even when N is initially unknown. -/
theorem exact_support (h : Balanced S D a b) {p : I} (hp : b p ≠ a p)
    {e : Coord r} (hs : ∀ k, diffBit a b p k ≠ 0 → k = D.tag e (D.cls k)) :
    ∀ k, diffBit a b p k ≠ 0 ↔ k = D.tag e (D.cls k) := by
  have val (i) : diffBit a b p (D.tag e i) = S.N (b p) - S.N (a p) := by
    rw [← h.classes p i, Finset.sum_eq_single (D.tag e i)]
    · simp [D.belongs]
    · intro k _ ne
      split
      · rename_i he
        by_contra nz
        exact ne ((hs k nz).trans (congrArg (D.tag e) he))
      · rfl
    · simp
  obtain ⟨l,hl⟩ := changed hp
  have nz : S.N (b p) - S.N (a p) ≠ 0 := by
    rw [← val (D.cls l), ← hs l hl]
    exact hl
  intro k
  refine ⟨hs k, fun ek => ?_⟩
  intro hz
  exact nz (((congrArg (diffBit a b p) ek).trans (val _)).symm.trans hz)

omit [Fintype L] in
theorem group_zero {G : Grid r I} {k : L} {i : Layer} {f : I → K}
    (h : ∀ p, G.layer p = i → f p ≠ 0 → b p = a p) : groupSum G a b k i f = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  split
  · rename_i he
    by_cases hz : f p = 0
    · rw [hz,zero_mul]
    · simp [diffBit,h p he hz]
  · rfl

omit [Fintype L] in
theorem group_mate {G : Grid r I} {p : I} {k : L} {i : Layer} {f : I → K}
    (ep : G.layer p = i) (hk : diffBit a b p k ≠ 0) (hf : f p ≠ 0)
    (h : groupSum G a b k i f = 0) :
    ∃ q, q ≠ p ∧ G.layer q = i ∧ f q ≠ 0 ∧ b q ≠ a q := by
  by_contra! hn
  unfold groupSum at h
  rw [Finset.sum_eq_single p] at h
  · rw [if_pos ep] at h
    exact mul_ne_zero hf hk h
  · intro q _ hq
    split
    · rename_i eq
      by_cases z : f q = 0
      · rw [z, zero_mul]
      · simp [diffBit, hn q hq eq z]
    · rfl
  · simp

theorem spread (h : Balanced S D a b) (hne : b ≠ a) {j : Layer} (hj : Agrees S.G j a b) :
    ∃ i, ThreeIn S.G i (fun p => b p ≠ a p) := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hne
  obtain ⟨k,hk⟩ := changed hp
  let i := S.G.layer p
  have zero : groupSum S.G a b k i (fun _ => 1) = 0 :=
    (h.labels k i j).trans (group_zero fun t ht _ => hj t ht)
  obtain ⟨q,hqp,eq,_,hq⟩ := group_mate (p:=p) rfl hk one_ne_zero zero
  refine ⟨i, ?_⟩
  by_contra no
  have supp (e : Coord r) (hem : e ∈ S.G.coords) (hd : S.G.word p e ≠ S.G.word q e) :
      ∀ l, diffBit a b p l ≠ 0 ↔ l = D.tag e (D.cls l) := by
    apply h.exact_support hp
    intro l hl
    by_contra ho
    let f := fun t => if S.G.word t e = S.G.word p e then (1:K) else 0
    have H : groupSum S.G a b l i f = 0 :=
      (h.outside l i j e hem ho (S.G.word p e)).trans (group_zero fun t ht _ => hj t ht)
    obtain ⟨s,hsp,es,fs,hs⟩ := group_mate (p:=p) rfl hl (by simp [f]) H
    have hqs : q ≠ s := by
      rintro rfl
      simp [f, Ne.symm hd] at fs
    exact no ⟨p,q,s,hqp.symm,hsp.symm,hqs,rfl,eq,es,hp,hq,hs⟩
  obtain ⟨e,he,ed⟩ := S.G.diff hqp.symm
  obtain ⟨u,hu,une,ud⟩ := S.G.far eq.symm he ed
  apply une
  apply D.unique
  funext t
  have nz := (supp u hu ud (D.tag u t)).mpr (by rw [D.belongs])
  simpa only [D.belongs] using (supp e he ed (D.tag u t)).mp nz

end Balanced
end Model
end UnitDistance
