import UnitDistance.ExactMotion

noncomputable section
namespace UnitDistance.Model.Spec
open Filter
open scoped ComplexConjugate
variable {I : Type} {r : ℕ} [Fintype I] [DecidableEq I] {G : Grid r I}

theorem Draw.recognizes {p : Vertex r I → CC} {d : CC} (H : Draw G p d)
    (a b : Vertex r I) :
    ∀ᶠ u in generic, UnitVec (p b u/d u - p a u/d u) → UnitIdentity G a b := by
  have f := H.diff a b
  have L := (f.main.mul f.rev).sub (H.factor.main.mul H.factor.rev)
  filter_upwards [L.zero_iff,H.denom] with u h0 hd
  intro h
  rw [div_sub_div_same,UnitVec,map_div₀,div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero hd (by simpa using hd))] at h
  exact fun s t => sub_eq_zero.mp (h0.mp (sub_eq_zero.mpr h) s t)

theorem local_exact (prof : Profile G) : ∃ p, LocalRealization G p ∧
    ∀ a b, Same G a b → UnitVec (p b - p a) → Adj G a b ∨ Adj G b a := by
  classical
  choose p hp using (fun a => edge_ready G (fun _ _ => false) a)
  obtain ⟨d,hd⟩ := normal_ready G
  have H : Draw G p d := ⟨hp,hd⟩
  let P := fun u a => p a u / d u
  have inj : ∀ᶠ u in generic, ∀ a b, b ≠ a → P u b ≠ P u a := by
    simp only [eventually_all]
    exact H.separates
  have good : ∀ᶠ u in generic, ∀ a b c, Same G a b → Same G a c → b ≠ a → c ≠ a → c ≠ b →
      det (P u b - P u a) (P u c - P u a) ≠ 0 := by
    simp only [eventually_all]
    exact H.avoids
  have unit : ∀ᶠ u in generic, ∀ a b, Adj G a b → UnitVec (P u b - P u a) := by
    simp only [eventually_all]
    exact H.length
  have rev : ∀ᶠ u in generic, ∀ a b, UnitVec (P u b - P u a) → UnitIdentity G a b := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    exact H.recognizes a
  obtain ⟨u,hi,hg,he,hr⟩ := (inj.and (good.and (unit.and rev))).exists
  exact ⟨P u,⟨fun a => ((hp a).rat u).div (hd.rat u),
    fun a b e => by_contra fun hn => hi b a hn e,hg,he⟩,
    fun a b same h => (hr a b h).adj prof same⟩

theorem global_exact (prof : Profile G) :
    ∃ q : Vertex r I → ℂ, Function.Injective q ∧ (∀ a, Gaussian (q a)) ∧
      (∀ a b c, b ≠ a → c ≠ a → c ≠ b → area (q a) (q b) (q c) ≠ 0) ∧
      ∀ a b, UnitVec (q b - q a) ↔ Adj G a b ∨ Adj G b a := by
  classical
  obtain ⟨p,h,rev⟩ := local_exact prof
  let s := partition (layout G) (tags r)
  let cl := Quotient.mk s
  letI : Finite (Quotient s) := Finite.of_surjective cl Quotient.mk_surjective
  obtain ⟨q,hq,rq,eq,gq⟩ := translate p h.inj h.rational cl
    (fun a b c ab ac => h.good a b c (Quotient.exact ab) (Quotient.exact ac))
  obtain ⟨w,hw,rw',gw,ew,uw⟩ := clear_cross q cl hq rq gq
  have e (a b) (he : cl a = cl b) : w b-w a = p b-p a := (ew a b he).trans (eq a b he)
  have unit (a b) (ab : Adj G a b) : UnitVec (w b-w a) := by
    rw [e a b (Quotient.sound ab.same)]
    exact h.unit a b ab
  refine ⟨w,hw,rw',gw,fun a b => ⟨?_,?_⟩⟩
  · intro h1
    have he := uw a b h1
    rw [e a b he] at h1
    exact rev a b (Quotient.exact he) h1
  · rintro (ab|ba)
    · exact unit a b ab
    · rw [← neg_sub (w a) (w b)]
      simpa only [UnitVec,map_neg,neg_mul_neg] using unit b a ba

end UnitDistance.Model.Spec

namespace UnitDistance.Plane
open Model Model.Spec

theorem exact_cube {I : Type} {r : ℕ} [Fintype I] [DecidableEq I] {G : Grid r I}
    (prof : Profile G) :
    ∃ q : Vertex r I → Point, Placement q ∧
      ∀ a b, dist2 (q a) (q b) = 1 ↔ Adj G a b ∨ Adj G b a := by
  obtain ⟨p,hp,rp,g,u⟩ := global_exact prof
  choose x y he using rp
  let q : Vertex r I → Point := fun a => (x a,y a)
  have e (a) : embed (q a) = p a := (he a).symm
  refine ⟨q,⟨fun a b h => hp (by rw [← e a,← e b,h]),
    fun a b c ba ca cb => embed_area _ _ _ (by simp only [e]; exact g a b c ba ca cb)⟩,?_⟩
  intro a b
  rw [← u,← e a,← e b]
  exact ⟨unit_embed _ _,embed_unit _ _⟩

end UnitDistance.Plane
