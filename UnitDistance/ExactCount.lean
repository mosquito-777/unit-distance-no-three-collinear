import UnitDistance.ExactCube

noncomputable section
namespace UnitDistance
open Model Model.Spec Plane
namespace Enumeration
variable {I : Type} {r : ℕ} [DecidableEq I] {G : Grid r I}

theorem endpoints {l : Line G} {a b : Vertex r I} (h : l.Mask (tags r) a b) :
    ∃ f : Bits l, endpoint l f false = a ∧ endpoint l f true = b := by
  let f : Bits l := fun x => a x.val.1 x.val.2
  have point (p k) : endpoint l f false p k = a p k ∧ endpoint l f true p k = b p k := by
    have he := h p k
    change diffBit a b p k = if On l (p,k) then 1 else 0 at he
    by_cases ht : On l (p,k)
    · rw [if_pos ht] at he
      simp only [endpoint,dif_pos ht,diffBit] at he ⊢
      cases ea : a p k <;> cases eb : b p k
      all_goals norm_num [bit,ea,eb] at he
      exact ⟨rfl,rfl⟩
    · rw [if_neg ht] at he
      simp [endpoint,ht,f,diff_zero.mp he]
  exact ⟨f,funext fun p => funext fun k => (point p k).1,
    funext fun p => funext fun k => (point p k).2⟩

theorem all_pairs [Fintype I] (a b : Vertex r I) :
    Adj G a b ∨ Adj G b a ↔ ∃ s, pair (id : Line G → Line G) s = (a,b) := by
  constructor
  · rintro (⟨l,m⟩|⟨l,m⟩)
    · obtain ⟨f,e,h⟩ := endpoints m
      exact ⟨(⟨l,f⟩,false),Prod.ext e h⟩
    · obtain ⟨f,e,h⟩ := endpoints m
      exact ⟨(⟨l,f⟩,true),Prod.ext h e⟩
  · rintro ⟨⟨⟨l,f⟩,v⟩,e⟩
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    change endpoint l f v = a at e1
    change endpoint l f (!v) = b at e2
    subst a; subst b
    cases v
    · exact Or.inl ⟨l,endpoint_mask l f⟩
    · exact Or.inr ⟨l,endpoint_mask l f⟩

instance line_fintype [Fintype I] : Fintype (Line G) :=
  Fintype.ofInjective Line.site (fun _ _ h => line_eq h)

theorem count_exact_image {A B : Type} [Fintype A] [Fintype B] {p : A → Point}
    (h : Placement p) (f : B → A × A) (hf : Function.Injective f)
    (hu : ∀ a b, dist2 (p a) (p b) = 1 ↔ ∃ i, f i = (a,b)) :
    let s := Finset.univ.image p
    s.card = Fintype.card A ∧ General s ∧ edges s = Fintype.card B / 2 := by
  let s := Finset.univ.image p
  have m (a) : p a ∈ s := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  refine ⟨(Finset.card_image_of_injective _ h.inj).trans Finset.card_univ,?_,?_⟩
  · intro a ha b hb c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    exact fun ba ca cb => h.triples i j k (mt (congrArg p) ba)
      (mt (congrArg p) ca) (mt (congrArg p) cb)
  · let g : B → Ordered s := fun b =>
      ⟨(⟨p (f b).1,m _⟩,⟨p (f b).2,m _⟩),(hu _ _).mpr ⟨b,rfl⟩⟩
    have hg : Function.Injective g := by
      intro a b e
      exact hf (Prod.ext (h.inj (congrArg (fun z : Ordered s => z.val.1.val) e))
        (h.inj (congrArg (fun z : Ordered s => z.val.2.val) e)))
    have hs : Function.Surjective g := by
      rintro ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,hab⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨z,hz⟩ := (hu i j).mp hab
      refine ⟨z,Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
      · exact congrArg (fun t => p t.1) hz
      · exact congrArg (fun t => p t.2) hz
    exact congrArg (fun n => n/2) (Fintype.card_congr (Equiv.ofBijective g ⟨hg,hs⟩)).symm

theorem exact_realization [Fintype I] (prof : Profile G) :
    ∃ q : Vertex r I → Point, Placement q ∧
      (∀ a b, dist2 (q a) (q b) = 1 ↔ Adj G a b ∨ Adj G b a) ∧
      (Finset.univ.image q).card = 2^(M r I) ∧ General (Finset.univ.image q) ∧
      edges (Finset.univ.image q) = Fintype.card (Line G) * 2^(M r I - 9) := by
  obtain ⟨q,hq,hu⟩ := exact_cube prof
  let L := (id : Line G → Line G)
  obtain ⟨h,g,b⟩ := count_exact_image hq _ (pair_inj L Function.injective_id)
    (fun a b => (hu a b).trans (all_pairs a b))
  rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_div_cancel _ (by decide),sample_count] at b
  exact ⟨q,hq,hu,h.trans vertex_count,g,b⟩

end Enumeration
end UnitDistance
