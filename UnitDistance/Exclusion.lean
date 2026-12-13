import UnitDistance.Groups

/-! Exclusion of the swapped identity for every triple satisfying the
linear constraints. This is an identity in the local model, before any
choice of rational parameters. -/
noncomputable section
namespace UnitDistance.Model

variable {I L : Type} {r : ℕ} {a b c : Cube I L} {G : Grid r I} {i : Layer}

theorem ThreeIn.mono {U V : I → Prop} (h : ThreeIn G i U)
    (f : ∀ p, U p → V p) : ThreeIn G i V := by
  obtain ⟨p,q,s,u,v,w,hp,hq,hs,x,y,z⟩ := h
  exact ⟨p,q,s,u,v,w,hp,hq,hs,f p x,f q y,f s z⟩

theorem Moves.turn {p : I} (h : Moves a b c p) : Moves b a c p := by
  by_cases e : a p = b p
  · exact Or.inr (by rw [← e]; exact h.resolve_left (not_not.mpr e.symm))
  · exact Or.inl e

variable [Fintype I] [Fintype L] {S : Scheme r I L} {D : Tags r L}

/-- Two layers with at most one changed word each force the full label triple
at a changed word. The other layer only needs an upper bound on its support. -/
theorem Balanced.singleton (h : Balanced S D a b) {p q : I}
    (hp : b p ≠ a p)
    (up : ∀ t, S.G.layer t = S.G.layer p → b t ≠ a t → t = p)
    (uq : ∀ t, S.G.layer t = S.G.layer q → b t ≠ a t → t = q)
    {e} (hem : e ∈ S.G.coords) (hd : S.G.word p e ≠ S.G.word q e) :
    ∀ k, diffBit a b p k ≠ 0 ↔ k = D.tag e (D.cls k) := by
  apply h.exact_support hp
  intro k hk
  by_contra ho
  let f := fun t => if S.G.word t e = S.G.word p e then (1:K) else 0
  have z : groupSum S.G a b k (S.G.layer q) f = 0 := by
    apply Balanced.group_zero
    intro t ht ft
    by_contra hn
    rw [uq t ht hn] at ft
    simp [f,hd.symm] at ft
  have eq := h.outside k (S.G.layer p) (S.G.layer q) e hem ho (S.G.word p e)
  obtain ⟨s,hsp,es,_,hs⟩ := Balanced.group_mate (p:=p) rfl hk (by simp) (eq.trans z)
  exact hsp (up s es hs)

theorem bit_unique {x y z : Bool} (h : (y ≠ x) ↔ (z ≠ x)) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

variable [DecidableEq I]

/-- Under the determinant identity a layer cannot have three active sites. -/
theorem no_heavy (hab : Balanced S D a b) (hac : Balanced S D a c)
    (hbc : Balanced S D b c) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (bad : S.Flat a b c) (i : Layer) (three : ThreeIn S.G i (Moves a b c)) : False := by
  obtain ⟨p,q,_,hpq,_,_,ep,eq,_,hp,hq,_⟩ := id three
  rcases S.missing_pair bad hpq (ep.trans eq.symm) hp hq with e|e|e
  · rw [ep] at e
    exact S.absent_bound (S.flat_swap bad) ba (hab.total e) e (three.mono fun _ m => Or.symm m)
  · rw [ep] at e
    exact S.absent_bound bad ca (hac.total e) e three
  · rw [ep] at e
    exact S.absent_bound (S.flat_turn bad) cb (hbc.total e) e (three.mono fun _ m => m.turn)

theorem exclude (hab : Balanced S D a b) (hac : Balanced S D a c)
    (hbc : Balanced S D b c) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    ¬ S.Flat a b c := by
  intro bad
  have nh := no_heavy hab hac hbc ba ca cb bad
  have nab (i) (h : Agrees S.G i a b) : False := by
    obtain ⟨j,t⟩ := hab.spread ba h
    exact nh j (t.mono fun _ u => Or.inl u)
  have nac (i) (h : Agrees S.G i a c) : False := by
    obtain ⟨j,t⟩ := hac.spread ca h
    exact nh j (t.mono fun _ u => Or.inr u)
  have nbc (i) (h : Agrees S.G i b c) : False := by
    obtain ⟨j,t⟩ := hbc.spread cb h
    apply nh j
    apply t.mono
    intro k u
    by_cases e : b k = a k
    · exact Or.inr (by rw [← e]; exact u)
    · exact Or.inl e
  have single (p q) (he : S.G.layer p = S.G.layer q)
      (hp : Moves a b c p) (hq : Moves a b c q) : p = q := by
    by_contra ne
    rcases S.missing_pair bad ne he hp hq with e|e|e
    · exact nab _ e
    · exact nac _ e
    · exact nbc _ e
  have find (i) : ∃ p, S.G.layer p = i ∧ b p ≠ a p := by
    by_contra! none
    exact nab i none
  obtain ⟨p,ep,hp⟩ := find .first
  obtain ⟨q,eq,hq⟩ := find .second
  have mp : Moves a b c p := Or.inl hp
  have mq : Moves a b c q := Or.inl hq
  have hpq : p ≠ q := by rintro rfl; rw [ep] at eq; contradiction
  obtain ⟨e,hem,hd⟩ := S.G.diff hpq
  have cp : c p ≠ a p := by
    intro ec
    apply nac (S.G.layer p)
    intro t et
    by_contra ne
    exact ne ((single t p et (Or.inr ne) mp) ▸ ec)
  have h1 := hab.singleton hp (fun t ht h => single t p ht (Or.inl h) mp)
    (fun t ht h => single t q ht (Or.inl h) mq) hem hd
  have h2 := hac.singleton cp (fun t ht h => single t p ht (Or.inr h) mp)
    (fun t ht h => single t q ht (Or.inr h) mq) hem hd
  apply nbc (S.G.layer p)
  intro t et
  by_cases m : Moves a b c t
  · rw [single t p et m mp]
    funext k
    apply bit_unique
    simpa only [ne_eq, diff_zero] using (h2 k).trans (h1 k).symm
  · simp only [Moves, not_or, not_not] at m
    exact m.2.trans m.1.symm

end UnitDistance.Model
