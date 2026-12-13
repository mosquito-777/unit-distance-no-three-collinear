import UnitDistance.Admissible

/-! Simultaneous specialization inside all equivalence classes.
A single choice works even though the number of vertices is exponential. -/
noncomputable section
namespace UnitDistance.Model.Spec
open Filter
open scoped ComplexConjugate

def det (x y : ℂ) := x * conj y - y * conj x
def UnitVec (x : ℂ) := x * conj x = 1

theorem det_div (x y d : ℂ) : det (x/d) (y/d) = det x y / (d*conj d) := by
  unfold det
  rw [map_div₀,map_div₀,div_mul_div_comm,div_mul_div_comm,← sub_div]

theorem length_transfer {x y d : ℂ} (hd : d ≠ 0) (hy : y ≠ 0)
    (h : x*y = d*conj y) : UnitVec (x/d) := by
  have e : x/d = conj y / y := (div_eq_div_iff hd hy).mpr (by rw [h,mul_comm d])
  unfold UnitVec
  rw [e,map_div₀,starRingEnd_self_apply,div_mul_div_comm,mul_comm y]
  exact div_self (mul_ne_zero (by simpa using hy) hy)

variable {I : Type} {r : ℕ} [Fintype I] [DecidableEq I] {G : Grid r I}
abbrev Vertex (r : ℕ) (I : Type) := Cube I (Label r)

def Adj (G : Grid r I) (a b : Vertex r I) := ∃ l : Line G, l.Mask (tags r) a b

def Same (G : Grid r I) (a b : Vertex r I) := Balanced (layout G) (tags r) a b

theorem Adj.same {a b : Vertex r I} (h : Adj G a b) : Same G a b := by
  obtain ⟨_,m⟩ := h
  exact m.balanced _

structure Draw (G : Grid r I) (p : Vertex r I → CC) (d : CC) : Prop where
  node : ∀ a, Models ((layout G).edge (fun _ _ => false) a) (p a)
  factor : Models (normal G) d

namespace Draw
variable {p : Vertex r I → CC} {d : CC} (H : Draw G p d)
include H

theorem diff (a b : Vertex r I) : Models ((layout G).edge a b) (p b - p a) := by
  have eq : (layout G).edge a b =
      (layout G).edge (fun _ _ => false) b - (layout G).edge (fun _ _ => false) a :=
    funext fun s => funext fun t => (layout G).edge_sub _ a b s t
  rw [eq]
  exact (H.node b).sub (H.node a)

theorem denom : ∀ᶠ u in generic, d u ≠ 0 :=
  H.factor.main.zero_iff.mono fun _ e => mt e.mp (normal_ne G)

theorem separates (a b : Vertex r I) (h : b ≠ a) :
    ∀ᶠ u in generic, p b u / d u ≠ p a u / d u := by
  filter_upwards [(H.diff a b).main.zero_iff, H.denom] with u h0 hd
  intro e
  exact h ((layout G).edge_separates (h0.mp (sub_eq_zero.mpr ((div_left_inj' hd).mp e))))

theorem avoids (a b c : Vertex r I) (ab : Same G a b) (ac : Same G a c)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    ∀ᶠ u in generic, det (p b u / d u - p a u / d u) (p c u / d u - p a u / d u) ≠ 0 := by
  have f := H.diff a b
  have g := H.diff a c
  have l := (f.main.mul g.rev).sub (g.main.mul f.rev)
  filter_upwards [l.zero_iff,H.denom] with u h0 hd
  rw [div_sub_div_same,div_sub_div_same,det_div]
  apply div_ne_zero _ (mul_ne_zero hd (by simpa using hd))
  intro bad
  obtain ⟨s,t,hn⟩ := mask_class_exclusion ab ac ba ca cb
  exact hn ((h0.mp bad) s t)

theorem length (a b : Vertex r I) (h : Adj G a b) :
    ∀ᶠ u in generic, UnitVec (p b u / d u - p a u / d u) := by
  obtain ⟨l,m⟩ := h
  obtain ⟨y,hy⟩ := triple_ready G l
  have E := ((H.diff a b).main.mul hy.main).sub (H.factor.main.mul hy.rev)
  filter_upwards [E.zero_iff,H.denom,hy.main.zero_iff] with u h0 hd h1
  rw [div_sub_div_same]
  apply length_transfer hd (mt h1.mp (triple_ne G l))
  apply sub_eq_zero.mp
  exact h0.mpr (fun s t => sub_eq_zero.mpr (m.product s t))

end Draw

structure LocalRealization (G : Grid r I) (p : Vertex r I → ℂ) : Prop where
  rational : ∀ a, Gaussian (p a)
  inj : Function.Injective p
  good : ∀ a b c, Same G a b → Same G a c → b ≠ a → c ≠ a → c ≠ b →
    det (p b - p a) (p c - p a) ≠ 0
  unit : ∀ a b, Adj G a b → UnitVec (p b - p a)

theorem local_realization (G : Grid r I) : ∃ p, LocalRealization G p := by
  classical
  choose p hp using (fun a => edge_ready G (fun _ _ => false) a)
  obtain ⟨d,hd⟩ := normal_ready G
  have H : Draw G p d := ⟨hp,hd⟩
  let P := fun u a => p a u / d u
  have inj : ∀ᶠ u in generic, ∀ a b, b ≠ a → P u b ≠ P u a := by
    simp only [eventually_all]
    intro a b h
    exact H.separates a b h
  have good : ∀ᶠ u in generic, ∀ a b c, Same G a b → Same G a c → b ≠ a → c ≠ a → c ≠ b →
      det (P u b - P u a) (P u c - P u a) ≠ 0 := by
    simp only [eventually_all]
    exact H.avoids
  have unit : ∀ᶠ u in generic, ∀ a b, Adj G a b → UnitVec (P u b - P u a) := by
    simp only [eventually_all]
    exact H.length
  obtain ⟨u,hi,hg,he⟩ := (inj.and (good.and unit)).exists
  exact ⟨P u, fun a => ((hp a).rat u).div (hd.rat u),
    fun a b e => Classical.byContradiction fun hn => hi b a hn e, hg, he⟩

end UnitDistance.Model.Spec
