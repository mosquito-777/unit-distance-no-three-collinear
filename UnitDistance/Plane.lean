import UnitDistance.Translate

/-! Rational plane conventions. A unit edge is counted in both orientations
before dividing by two. Self-pairs cannot have squared distance one. -/
noncomputable section
namespace UnitDistance.Plane
open Model Model.Spec
open scoped ComplexConjugate

abbrev Point := ℚ × ℚ
def embed (p : Point) := coord p.1 p.2

def dist2 (p q : Point) : ℚ := (q.1-p.1)^2 + (q.2-p.2)^2
def orient (p q r : Point) : ℚ :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

theorem embed_unit (p q : Point) (h : UnitVec (embed q - embed p)) : dist2 p q = 1 := by
  have e : (dist2 p q : ℂ) = (embed q - embed p) * conj (embed q - embed p) := by
    simp only [embed,coord,dist2,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,
      map_add,map_sub,map_mul,Complex.conj_I,map_ratCast]
    linear_combination ((q.2:ℂ)-p.2)^2 * Complex.I_sq
  exact Rat.cast_injective (α:=ℂ) (by rw [e, Rat.cast_one]; exact h)

theorem embed_area (p q r : Point) (h : area (embed p) (embed q) (embed r) ≠ 0) :
    orient p q r ≠ 0 := by
  have e : area (embed p) (embed q) (embed r) = -2*Complex.I*(orient p q r:ℂ) := by
    simp only [embed,coord,orient,area,det,Rat.cast_sub,Rat.cast_mul,
      map_add,map_sub,map_mul,Complex.conj_I,map_ratCast]
    ring
  intro z
  exact h (by rw [e,z,Rat.cast_zero,mul_zero])

variable {A : Type}
structure Placement (p : A → Point) : Prop where
  inj : Function.Injective p
  triples : ∀ a b c, b ≠ a → c ≠ a → c ≠ b → orient (p a) (p b) (p c) ≠ 0

def General (s : Finset Point) := ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
    b ≠ a → c ≠ a → c ≠ b → orient a b c ≠ 0

abbrev Ordered (s : Finset Point) :=
  {e : (↥s × ↥s) // dist2 e.1.val e.2.val = 1}
def edges (s : Finset Point) := Fintype.card (Ordered s) / 2

theorem as_pairs {p : A → ℂ} (hp : Function.Injective p) (rat : ∀ a, Gaussian (p a))
    (good : ∀ a b c, b ≠ a → c ≠ a → c ≠ b → area (p a) (p b) (p c) ≠ 0) :
    ∃ q : A → Point, Placement q ∧ ∀ a b, UnitVec (p b-p a) → dist2 (q a) (q b) = 1 := by
  choose x y he using rat
  let q : A → Point := fun a => (x a,y a)
  have e (a) : embed (q a) = p a := (he a).symm
  exact ⟨q,⟨fun a b h => hp (by rw [← e a,← e b,h]),
    fun a b c ba ca cb => embed_area _ _ _ (by simp only [e]; exact good a b c ba ca cb)⟩,
    fun a b h => embed_unit _ _ (by simp only [e]; exact h)⟩

theorem rational_cube {I : Type} {r : ℕ} [Fintype I] [DecidableEq I] (G : Grid r I) :
    ∃ q : Vertex r I → Point, Placement q ∧ ∀ a b, Adj G a b → dist2 (q a) (q b) = 1 := by
  obtain ⟨p,h,rp,g,u⟩ := global_realization G
  obtain ⟨q,hq,eq⟩ := as_pairs h rp g
  exact ⟨q,hq, fun a b ab => eq a b (u a b ab)⟩

theorem count_image [Fintype A] {p : A → Point} (h : Placement p)
    {B : Type} [Fintype B] (f : B → A × A) (hf : Function.Injective f)
    (hu : ∀ b, dist2 (p (f b).1) (p (f b).2) = 1) :
    ∃ s : Finset Point, s.card = Fintype.card A ∧ General s ∧
      Fintype.card B / 2 ≤ edges s := by
  let s := Finset.univ.image p
  have m (a) : p a ∈ s := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  refine ⟨s,(Finset.card_image_of_injective _ h.inj).trans Finset.card_univ,?_,?_⟩
  · intro a ha b hb c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    exact fun ba ca cb => h.triples i j k (mt (congrArg p) ba)
      (mt (congrArg p) ca) (mt (congrArg p) cb)
  · let g : B → Ordered s := fun b =>
      ⟨(⟨p (f b).1,m _⟩,⟨p (f b).2,m _⟩),hu b⟩
    have hg : Function.Injective g := by
      intro a b e
      exact hf (Prod.ext (h.inj (congrArg (fun z : Ordered s => z.val.1.val) e))
        (h.inj (congrArg (fun z : Ordered s => z.val.2.val) e)))
    exact Nat.div_le_div_right (Fintype.card_le_of_injective g hg)

end UnitDistance.Plane
