import UnitDistance.UnitRoots

noncomputable section
namespace UnitDistance.Model.Spec
open Construction
variable {r : ℕ} {I : Type} {G : Grid r I}

def Profile (G : Grid r I) : Prop :=
  ∃ m : Letter → ℕ, ∀ p j, (G.coords.map (G.word p)).count j =
    m j + if letter (G.layer p) = j then 1 else 0

theorem other_layer (i : Layer) : ∃ j : Layer, j ≠ i := by
  cases i
  · exact ⟨.second,by decide⟩
  · exact ⟨.first,by decide⟩
  · exact ⟨.first,by decide⟩

theorem Profile.fill (h : Profile G) {p : Layer → I} (ep : ∀ i, G.layer (p i) = i)
    {e} (he : e ∈ G.coords)
    (out : ∀ i j f, f ∈ G.coords → f ≠ e → G.word (p i) f = G.word (p j) f)
    (i) : G.word (p i) e = letter i := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨j,ne⟩ := other_layer i
  have eq : (G.coords.erase e).map (G.word (p i)) = (G.coords.erase e).map (G.word (p j)) :=
    List.map_congr_left fun f hf => out i j f (List.mem_of_mem_erase hf)
      (fun ef => G.nodup.not_mem_erase (ef ▸ hf))
  have per := List.perm_cons_erase he
  have a := hm (p i) (letter i)
  have b := hm (p j) (letter i)
  rw [(per.map _).count_eq,List.map_cons,eq,ep] at a
  rw [(per.map _).count_eq,List.map_cons,ep] at b
  by_contra bad
  simp [bad,letter_inj.ne ne,List.count_cons] at a b
  split at b <;> omega

variable [Fintype I] [DecidableEq I] {a b : Vertex r I}

omit [DecidableEq I] in
theorem recover_line (prof : Profile G) (same : Same G a b)
    {p : Layer → I} (ep : ∀ i, G.layer (p i) = i) (hp : ∀ i, b (p i) ≠ a (p i))
    (only : ∀ q, b q ≠ a q → q = p (G.layer q)) : ∃ l : Line G, l.site = p := by
  have uniq (i) (q) (hq : G.layer q = G.layer (p i)) (h : b q ≠ a q) : q = p i := by
    simpa only [hq,ep] using only q h
  have ne : p .first ≠ p .second := by
    intro e
    have hh := congrArg G.layer e
    rw [ep,ep] at hh
    contradiction
  obtain ⟨e,he,hd⟩ := G.diff ne
  have supp := Balanced.singleton same (hp .first) (uniq .first) (uniq .second) he hd
  have agree (i f) (hf : f ∈ G.coords) (hfe : f ≠ e) :
      G.word (p .first) f = G.word (p i) f := by
    by_contra nd
    have su := Balanced.singleton same (hp .first) (uniq .first) (uniq i) hf nd
    apply hfe
    apply (tags r).unique
    funext t
    have nz := (su ((tags r).tag f t)).mpr (by rw [(tags r).belongs])
    simpa only [(tags r).belongs] using (supp _).mp nz
  have out (i j f) (hf : f ∈ G.coords) (hne : f ≠ e) :
      G.word (p i) f = G.word (p j) f := (agree i f hf hne).symm.trans (agree j f hf hne)
  have fill := prof.fill ep he out
  exact ⟨⟨e,he,p,ep,out,fill .first,fill .second,fill .third⟩,rfl⟩

theorem recovered_value (same : Same G a b) (l : Line G)
    (hp : ∀ i, b (l.site i) ≠ a (l.site i))
    (only : ∀ q, b q ≠ a q → q = l.site (G.layer q)) (p : I) (k : Label r) :
    diffBit a b p k = if p = l.site (G.layer p) ∧ k = (tags r).tag l.e ((tags r).cls k)
       then (layout G).T b - (layout G).T a else 0 := by
  have uniq (i) (q) (hq : G.layer q = G.layer (l.site i)) (h : b q ≠ a q) :
      q = l.site i := by simpa only [hq,l.layer] using only q h
  have fill (i) : G.word (l.site i) l.e = letter i := by
    cases i
    · exact l.fill.1
    · exact l.fill.2.1
    · exact l.fill.2.2
  by_cases eq : p = l.site (G.layer p)
  · simp only [and_iff_right eq]
    generalize G.layer p = i at eq ⊢
    rw [eq]
    obtain ⟨j,hj⟩ := other_layer i
    have nd : G.word (l.site i) l.e ≠ G.word (l.site j) l.e := by
      rw [fill,fill]; exact letter_inj.ne hj.symm
    have su := Balanced.singleton same (hp i) (uniq i) (uniq j) l.mem nd
    split
    · rename_i hk
      have h1 := Balanced.layers same i
      change (∑ q, if G.layer q = i then (layout G).N (b q) - (layout G).N (a q) else 0) = _ at h1
      rw [Finset.sum_eq_single (l.site i)] at h1
      · rw [if_pos (l.layer i)] at h1
        rw [← h1, ← Balanced.classes same (l.site i) ((tags r).cls k), Finset.sum_eq_single k]
        · simp
        · intro t _ ne
          split
          · rename_i et
            by_contra nz
            exact ne (((su t).mp nz).trans ((congrArg ((tags r).tag l.e) et).trans hk.symm))
          · rfl
        · simp
      · intro t _ ne
        split
        · rename_i et
          have ht : b t = a t := by
            by_contra hn
            exact ne ((only t hn).trans (congrArg l.site et))
          rw [ht,sub_self]
        · rfl
      · simp
    · exact not_ne_iff.mp (mt (su k).mp (by assumption))
  · rw [if_neg (fun h => eq h.1)]
    exact diff_zero.mpr (congrFun (not_ne_iff.mp (mt (only p) eq)) k)

theorem UnitIdentity.adj (h : UnitIdentity G a b) (prof : Profile G) (same : Same G a b) :
    Adj G a b ∨ Adj G b a := by
  obtain ⟨p,ep,hp,s⟩ := h.one_per_layer same
  obtain ⟨l,rfl⟩ := recover_line prof same ep hp s
  have v := recovered_value same l hp s
  rcases h.sign with pos|neg
  · exact Or.inl ⟨l,fun q k => by rw [v,pos]⟩
  · right
    refine ⟨l,fun q k => ?_⟩
    rw [show diffBit b a q k = -diffBit a b q k by unfold diffBit; ring,v,neg]
    split <;> simp

end UnitDistance.Model.Spec
