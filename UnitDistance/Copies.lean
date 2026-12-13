import UnitDistance.Dimension

/-! Place arbitrarily many copies of a rational configuration and any
number of isolated points. Each copy is moved by translations only. -/
noncomputable section
namespace UnitDistance.Plane
open Model.Spec Polynomial Filter
open scoped ComplexConjugate

theorem embed_inj : Function.Injective embed := by
  intro p q e
  have h := congrArg Complex.re e
  have k := congrArg Complex.im e
  exact Prod.ext (by simpa [embed,coord] using h) (by simpa [embed,coord] using k)

theorem unit_embed (p q : Point) (h : dist2 p q = 1) : UnitVec (embed q - embed p) := by
  have e : (dist2 p q : ℂ) = (embed q - embed p) * conj (embed q - embed p) := by
    simp only [embed,coord,dist2,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,
      map_add,map_sub,map_mul,Complex.conj_I,map_ratCast]
    linear_combination ((q.2:ℂ)-p.2)^2 * Complex.I_sq
  rw [h,Rat.cast_one] at e
  exact e.symm

theorem area_embed (p q r : Point) (h : orient p q r ≠ 0) :
    area (embed p) (embed q) (embed r) ≠ 0 := by
  have e : area (embed p) (embed q) (embed r) = -2*Complex.I*(orient p q r:ℂ) := by
    simp only [embed,coord,orient,area,det,Rat.cast_sub,Rat.cast_mul,
      map_add,map_sub,map_mul,Complex.conj_I,map_ratCast]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast h)

variable {A : Type} [Finite A]

theorem disjoint_copies (p : A → ℂ) (c : A → ℕ)
    (hp : ∀ a b, c a = c b → p a = p b → a = b)
    (rat : ∀ a, Gaussian (p a)) :
    ∃ q : A → ℂ, Function.Injective q ∧ (∀ a, Gaussian (q a)) ∧
      (∀ a b, c a = c b → q b - q a = p b - p a) := by
  classical
  let q := fun (n : ℕ) a => p a + (c a:ℂ)*n
  have h : ∀ᶠ n in cofinite, ∀ a b, c a ≠ c b → q n a ≠ q n b := by
    simp only [eventually_all]
    intro a b hab
    let f : ℂ[X] := C (p a - p b) + C ((c a:ℂ) - c b)*X^1
    have fn : f ≠ 0 := by
      intro hz
      have hh := congrArg (fun t : ℂ[X] => t.coeff 1) hz
      simp only [f, coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_zero] at hh
      norm_num at hh
      exact hab (by exact_mod_cast sub_eq_zero.mp hh)
    filter_upwards [poly_avoid f fn] with n hn
    intro e
    apply hn
    simp only [f,eval_add,eval_C,eval_mul,eval_X,pow_one]
    unfold q at e
    linear_combination e
  obtain ⟨n,hn⟩ := h.exists
  refine ⟨q n,?_,fun a => (rat a).add ((Gaussian.nat _).mul (Gaussian.nat _)),?_⟩
  · intro a b he
    have e : c a = c b := Classical.byContradiction fun h => hn a b h he
    exact hp a b e (by simpa [q,e] using he)
  · intro a b e; simp [q,e]

/-- Arbitrary finite disjoint union, preserving distances within every
component and ensuring general position even across components. -/
theorem assemble (p : A → Point) (c : A → ℕ)
    (hp : ∀ a b, c a = c b → p a = p b → a = b)
    (good : ∀ a b e, c a = c b → c a = c e → b ≠ a → e ≠ a → e ≠ b →
       orient (p a) (p b) (p e) ≠ 0) :
    ∃ q : A → Point, Placement q ∧ ∀ a b, c a = c b → dist2 (p a) (p b) = 1 →
      dist2 (q a) (q b) = 1 := by
  obtain ⟨u,hu,ru,eu⟩ := disjoint_copies (fun a => embed (p a)) c
    (fun a b h e => hp a b h (embed_inj e)) (fun _ => ⟨_,_,rfl⟩)
  have gu : ∀ a b e, c a = c b → c a = c e → b ≠ a → e ≠ a → e ≠ b →
      area (u a) (u b) (u e) ≠ 0 := by
    intro a b e ab ae ba ea eb
    unfold area; rw [eu a b ab,eu a e ae]
    exact area_embed _ _ _ (good a b e ab ae ba ea eb)
  obtain ⟨v,hv,rv,ev,gv⟩ := translate u hu ru c gu
  obtain ⟨q,hq,eq⟩ := as_pairs hv rv gv
  refine ⟨q,hq,?_⟩
  intro a b ab he
  apply eq
  rw [ev a b ab, eu a b ab]
  exact unit_embed _ _ he

abbrev Pool (s : Finset Point) (m t : ℕ) := (Fin m × ↥s) ⊕ Fin t
variable {s : Finset Point} {m t : ℕ}

def label : Pool s m t → ℕ
  | .inl a => a.1.val
  | .inr i => m + i.val

def source : Pool s m t → Point
  | .inl a => a.2.val
  | .inr _ => (0,0)

theorem source_inj (a b : Pool s m t) (h : label a = label b) (e : source a = source b) :
    a = b := by
  cases a <;> cases b <;> simp only [label,source] at h e
  · exact congrArg Sum.inl (Prod.ext (Fin.ext h) (Subtype.ext e))
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

theorem source_good (hs : General s) (a b e : Pool s m t)
    (ab : label a = label b) (ae : label a = label e)
    (ba : b ≠ a) (ea : e ≠ a) (eb : e ≠ b) :
    orient (source a) (source b) (source e) ≠ 0 := by
  have inBlock : label a < m := by
    by_contra hn
    apply ba
    cases a <;> cases b <;> simp only [label] at * <;> first | omega | exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel ab.symm))
  have mem (p : Pool s m t) (h : label p < m) : source p ∈ s := by
    cases p with
    | inl z => exact z.2.property
    | inr z => simp [label] at h
  exact hs _ (mem a inBlock) _ (mem b (ab ▸ inBlock)) _ (mem e (ae ▸ inBlock))
    (mt (source_inj b a ab.symm) ba) (mt (source_inj e a ae.symm) ea)
    (mt (source_inj e b (ae.symm.trans ab)) eb)

def copyPair (t : ℕ) (z : Fin m × Ordered s) : Pool s m t × Pool s m t :=
  (.inl (z.1,z.2.val.1),.inl (z.1,z.2.val.2))

theorem copies (s : Finset Point) (hs : General s) (m t : ℕ) :
    ∃ u : Finset Point, u.card = m*s.card+t ∧ General u ∧ m*edges s ≤ edges u := by
  obtain ⟨p,hp,ep⟩ := assemble (source (s:=s) (m:=m) (t:=t)) label source_inj (source_good hs)
  have inj : Function.Injective (copyPair (s:=s) (m:=m) t) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    simp only [copyPair,Prod.mk.injEq,Sum.inl.injEq] at h
    exact Prod.ext h.1.1 (Subtype.ext (Prod.ext h.1.2 h.2.2))
  have ed (z : Fin m × Ordered s) :
      dist2 (p (copyPair t z).1) (p (copyPair t z).2) = 1 :=
    ep _ _ rfl z.2.property
  obtain ⟨u,hu,g,b⟩ := count_image hp _ inj ed
  simp only [Pool,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at hu b
  refine ⟨u,hu,g,le_trans ?_ b⟩
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

end UnitDistance.Plane
