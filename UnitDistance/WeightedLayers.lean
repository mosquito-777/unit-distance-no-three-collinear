import UnitDistance.Projection

/-! Weighted layer sums for pairs of differences. -/
noncomputable section
namespace UnitDistance.Cases
open Model Model.Spec Cleared SpanModel Construction
variable {I : Type} {r : ℕ} {G : Grid r I} {f g : Data I} {v : Vec K}

theorem inactive_line {u : Vec K} (h : ¬ active u) : onLine v u := by
  simp only [active,not_or,ne_eq,not_not] at h
  exact ⟨0,by simp [h.1,h.2]⟩

theorem inactive_zero {u : Vec K} (h : ¬active u) : u = 0 := by
  simp only [active,not_or,ne_eq,not_not] at h
  exact Prod.ext h.1 h.2

variable [Fintype I]
def part (G : Grid r I) (f : Data I) (i : Layer) (w : I → ℚ) :=
  ∑ p, if G.layer p = i then (w p : K) * f.N p else 0

def group (G : Grid r I) (f g : Data I) (i : Layer) (w : I → ℚ) : Vec K :=
  (part G f i w,part G g i w)

theorem part_cast (G : Grid r I) (w : I → ℚ) (u : W r I) (i : Layer) :
    part G (raw G u) i w = (letterSum G i w u : K) := by
  rw [letterSum,collect_eval,Rat.cast_sum,part]
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp [raw]

theorem group_line (hv : active v) (i : Layer) (w : I → ℚ)
    (h : ∀ p, G.layer p = i → onLine v (nn f g p)) :
    onLine v (group G f g i w) := by
  apply onLineOfWedge hv
  simp only [group,part,wedge,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro p _
  split
  · rename_i e
    have a := wedge_zero (h p e)
    simp only [wedge,nn] at a
    linear_combination (w p : K) * a
  · simp

theorem live_in_group {i : Layer} {w : I → ℚ} (h : active (group G f g i w)) :
    ∃ p, G.layer p = i ∧ w p ≠ 0 ∧ active (nn f g p) := by
  by_contra! none
  have zero (a : Data I) (ha : ∀ p, ¬active (nn f g p) → a.N p = 0) : part G a i w = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    split
    · rename_i e
      by_cases ne : w p = 0
      · simp [ne]
      · rw [ha p (none p e ne),mul_zero]
    · rfl
  rcases h with u|u
  · exact u (zero f fun p hp => congrArg Prod.fst (inactive_zero hp))
  · exact u (zero g fun p hp => congrArg Prod.snd (inactive_zero hp))

variable [DecidableEq I]
omit [DecidableEq I] in
theorem group_single {i : Layer} {w : I → ℚ} {p : I} (ep : G.layer p = i) (wp : w p = 1)
    (h : ∀ q, G.layer q = i → w q ≠ 0 → active (nn f g q) → q = p) :
    group G f g i w = nn f g p := by
  have aux (a : Data I) (ha : ∀ q, ¬active (nn f g q) → a.N q = 0) :
      part G a i w = a.N p := by
    rw [part,Finset.sum_eq_single p]
    · simp [ep,wp]
    · intro q _ ne
      split
      · rename_i e
        by_cases z : w q = 0
        · simp [z]
        · rw [ha q (fun hn => ne (h q e z hn)),mul_zero]
      · rfl
    · simp
  exact Prod.ext (aux f fun q hq => congrArg Prod.fst (inactive_zero hq))
    (aux g fun q hq => congrArg Prod.snd (inactive_zero hq))

structure Hyp (G : Grid r I) (f g : Data I) : Prop where
  bad : Swapped G.x (G.rep f) (G.rep g)
  nc : NoDirection f g
  live : ∀ p, active (nn f g p) → active (xy f g p)
  sums : ∀ i, group G f g i (fun _ => 1) = totals f g
  letters : ∀ i j x, letter i ≠ x → letter j ≠ x → ∀ w, ByLetter G x w →
    group G f g i w = group G f g j w

theorem Hyp.layer_line (h : Hyp G f g) {p q : I} (ne : p ≠ q)
    (he : G.layer p = G.layer q) (hp : active (xy f g p)) (hq : active (xy f g q)) :
    ∀ t, G.layer t = G.layer p → onLine (xy f g p) (nn f g t) := by
  intro t ht
  by_cases ht' : active (nn f g t)
  · by_cases e : p = t
    · subst t; exact (sameLayerOfIdentity G f g h.bad ne he hp hq).1.1
    · exact (sameLayerOfIdentity G f g h.bad e ht.symm hp (h.live _ ht')).2.1
  · exact inactive_line ht'

theorem of_coset {a b c : Vertex r I} (ab : InCoset G a b) (ac : InCoset G a c)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) (bad : (layout G).Flat a b c) :
    Hyp G ((layout G).delta a b) ((layout G).delta a c) := by
  constructor
  · exact bad
  · exact no_common_direction _ ba ca cb
  · intro p hp
    apply ((layout G).moves_iff a b c p).mp
    rcases hp with e|e
    · left;intro he;apply e; simp [nn,Scheme.delta,he]
    · right;intro he;apply e; simp [nn,Scheme.delta,he]
  · intro i
    rw [← raw_delta,← raw_delta]
    unfold group
    rw [part_cast,part_cast,layer_sums ab i .first,layer_sums ac i .first]
    rfl
  · intro i j x hi hj w hw
    rw [← raw_delta,← raw_delta]
    unfold group
    rw [part_cast,part_cast,part_cast,part_cast,letter_sums ab i j x hi hj hw,
      letter_sums ac i j x hi hj hw]

end UnitDistance.Cases
