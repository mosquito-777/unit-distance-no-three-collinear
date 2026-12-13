import UnitDistance.WeightedLayers

/-! The three alternatives of Section 5. In the middle case, a weight
distinguishing two sites transports a nonzero sum to a different layer. -/
noncomputable section
namespace UnitDistance.Cases
open Model Cleared SpanModel Construction
variable {I : Type} {r : ℕ} {G : Grid r I} {f g : Data I}
  {p q t : I} {v u : Vec K}

theorem rebase (hu : active u) (hv : onLine v u) (ha : Aligned f g v p) :
    Aligned f g u p :=
  ⟨recenter hu hv ha.1,recenter hu hv ha.2.1,recenter hu hv ha.2.2⟩

theorem distinguish (i : Layer) {a b : Letter} (ab : a ≠ b) :
    ∃ x, letter i ≠ x ∧ ¬(b = x ↔ a = x) := by
  by_cases h : letter i = a
  · exact ⟨b,h ▸ ab,fun e => ab (e.mp rfl)⟩
  · exact ⟨a,h,fun e => ab (e.mpr rfl).symm⟩

theorem next_layer (i : Layer) (x : Letter) : ∃ j, j ≠ i ∧ letter j ≠ x := by
  cases i <;> cases x <;> decide

namespace Hyp
variable [Fintype I] [DecidableEq I] (h : Hyp G f g)
include h

theorem one_bound (hv : active v) (ht : onLine v (totals f g))
    (hn : ∀ j, onLine v (nn f g j)) (ne : p ≠ q)
    (hp : active (xy f g p)) (hq : active (xy f g q))
    (ap : Aligned f g v p) (aq : Aligned f g v q) : False := by
  have mark : ∀ j ∈ ({p,q} : Finset I), active (xy f g j) ∧ Aligned f g v j := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro j (rfl|rfl)
    · exact ⟨hp,ap⟩
    · exact ⟨hq,aq⟩
  have k := (aligned_counts h.bad h.nc hv _ mark).2.2 ht hn
  simp [ne] at k

theorem two_bound (hv : active v) (ht : onLine v (totals f g))
    (ne : p ≠ q) (hp : active (xy f g p)) (hq : active (xy f g q))
    (ap : Aligned f g v p) (aq : Aligned f g v q)
    (at' : Aligned f g v t) (ht' : active (xy f g t)) : t = p ∨ t = q := by
  by_contra! no
  have mark : ∀ j ∈ ({t,p,q} : Finset I), active (xy f g j) ∧ Aligned f g v j := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro j (rfl|rfl|rfl)
    · exact ⟨ht',at'⟩
    · exact ⟨hp,ap⟩
    · exact ⟨hq,aq⟩
  have k := (aligned_counts h.bad h.nc hv _ mark).2.1 ht
  simp [ne,no.1,no.2] at k

theorem case_one (tot : active (totals f g)) (ne : p ≠ q)
    (he : G.layer p = G.layer q) (hp : active (xy f g p)) (hq : active (xy f g q)) : False := by
  obtain ⟨ap,aq⟩ := sameLayerOfIdentity G f g h.bad ne he hp hq
  have lt : onLine (xy f g p) (totals f g) := by
    rw [← h.sums (G.layer p)]
    exact group_line hp _ _ (h.layer_line ne he hp hq)
  exact h.one_bound tot (self_line _) (total_direction h.bad tot) ne hp hq
    (rebase tot lt ap) (rebase tot lt aq)

theorem case_three (tot : ¬active (totals f g)) (all : ∀ j, ¬active (nn f g j))
    (ne : p ≠ q) (he : G.layer p = G.layer q)
    (hp : active (xy f g p)) (hq : active (xy f g q)) : False := by
  obtain ⟨ap,aq⟩ := sameLayerOfIdentity G f g h.bad ne he hp hq
  exact h.one_bound hp (inactive_line tot) (fun j => inactive_line (all j)) ne hp hq ap aq

theorem mate (tot : ¬active (totals f g)) (np : active (nn f g p)) :
    ∃ q, p ≠ q ∧ G.layer p = G.layer q ∧ active (nn f g q) := by
  by_contra! no
  have e : group G f g (G.layer p) (fun _ => 1) = nn f g p := by
    refine group_single (p:=p) (w:=fun _ => 1) rfl (by rfl) ?_
    intro j ej _ nj
    by_contra ne
    exact no j (Ne.symm ne) ej.symm nj
  rw [h.sums] at e
  exact tot (e.symm ▸ np)

theorem case_two (tot : ¬active (totals f g)) (np : active (nn f g p)) : False := by
  classical
  obtain ⟨q,ne,he,nq⟩ := h.mate tot np
  have hp := h.live p np
  have hq := h.live q nq
  obtain ⟨ap,aq⟩ := sameLayerOfIdentity G f g h.bad ne he hp hq
  have lp := rebase np ap.1 ap
  have lq := rebase np ap.1 aq
  have bound := fun {t : I} => h.two_bound (t:=t) np (inactive_line tot) ne hp hq lp lq
  obtain ⟨e,hem,hd⟩ := G.diff ne
  obtain ⟨x,ix,hx⟩ := distinguish (G.layer p) hd
  obtain ⟨j,ji,jx⟩ := next_layer (G.layer p) x
  let w : I → ℚ := fun t => if (G.word t e = x ↔ G.word p e = x) then 1 else 0
  have byL : ByLetter G x w := by
    intro a b ha
    unfold w
    simp only [ha e hem]
  have wp : w p = 1 := by simp [w]
  have wq : w q = 0 := if_neg hx
  have ep : group G f g (G.layer p) w = nn f g p := by
    apply group_single rfl wp
    intro t et wt nt
    by_contra pt
    have ht := h.live t nt
    have at' := (sameLayerOfIdentity G f g h.bad (Ne.symm pt) et.symm hp ht).2
    have tq := (bound (rebase np ap.1 at') ht).resolve_left pt
    exact wt (tq.symm ▸ wq)
  have ej := (h.letters _ j x ix jx w byL).symm.trans ep
  have aj : active (group G f g j w) := by rw [ej]; exact np
  obtain ⟨t,et,_,nt⟩ := live_in_group aj
  obtain ⟨u,tu,eu,nu⟩ := h.mate tot nt
  have ht := h.live t nt
  have hu := h.live u nu
  have at' := (sameLayerOfIdentity G f g h.bad tu eu ht hu).1
  have link : onLine (xy f g t) (nn f g p) := by
    rw [← ej,← et]
    exact group_line ht _ _ (h.layer_line tu eu ht hu)
  rcases bound (rebase np link at') ht with rfl|rfl
  · exact ji et.symm
  · exact ji (et.symm.trans he.symm)

theorem single (he : G.layer p = G.layer q)
    (hp : active (xy f g p)) (hq : active (xy f g q)) : p = q := by
  by_contra ne
  by_cases ht : active (totals f g)
  · exact h.case_one ht ne he hp hq
  by_cases some : ∃ t, active (nn f g t)
  · obtain ⟨t,ht'⟩ := some
    exact h.case_two ht ht'
  · exact h.case_three ht (not_exists.mp some) ne he hp hq

end Hyp
end UnitDistance.Cases
