import UnitDistance.LineData

/-! A denominator-free form of the product formula (3).  All identities
hold even at a pole. Only the nonzero formal spacing is cancelled. -/
noncomputable section
namespace UnitDistance.Model
open Cleared

namespace Line
variable {I : Type} {r : ℕ} {G : Grid r I}

def threeDen (l : Line G) (s : R) := (s - G.x (l.site .first)) *
    (s - G.x (l.site .second)) * (s - G.x (l.site .third))

theorem jet_spacing (i : Layer) (e : Coord r) (d : R) :
    spacing e ^ 2 * (jet i 1 (v Z e) (v Z e ^ 2)).val d =
      gamma i * z^2 * (coeffB R i * spacing e ^ 2 + coeffA R i * spacing e * d + d^2) := by
  simp only [Quad.val,jet,map_one,map_pow]
  have hw := spacing_eq e
  linear_combination (gamma i * (coeffA R i * z * spacing e * d +
    d^2 * ((1 + z*ι (v Z e))*spacing e + z))) * hw

/-- Three consecutive simple-pole contributions in expanded form. -/
theorem product_ring (x w s t b : R) :
    (w^2 * (6*b) * ((s-x)*(s-(x+w))*(s-(x+3*w))) +
    (t-s) * (((s-(x+w))*(s-(x+3*w))) * (2*b*(3*w^2+(-4)*w*(t-s)+(t-s)^2)) +
      ((s-x)*(s-(x+3*w))) * ((-3)*b*((-2)*w^2+(-1)*w*(t-s)+(t-s)^2)) +
      ((s-x)*(s-(x+w))) * (1*b*(6*w^2+5*w*(t-s)+(t-s)^2)))) =
        w^2 * (6*b) * ((t-x)*(t-(x+w))*(t-(x+3*w))) := by ring

variable [Fintype I] [DecidableEq I] {l : Line G} {a b : Cube I (Label r)}

def term (l : Line G) (s t : R) (i : Layer) :=
  omitFactor G.x (l.site i) s * (jet i 1 (v Z l.e) (v Z l.e ^ 2)).val (t-s)

theorem Mask.expand_edge (m : l.Mask (tags r) a b) (s t : R) :
    (layout G).edge a b s t =
      den G.x s * (6*z^2) + (t-s) * (l.term s t .first + l.term s t .second + l.term s t .third) := by
  let f := (layout G).delta a b
  change num G.x (G.rep f) s t = _
  rw [num]
  have hb : (G.rep f).base = 6*z^2 := by
    change 6*z^2 * ι ((layout G).delta a b).total = _
    rw [m.total_one,map_one,mul_one]
  let u := fun p => omitFactor G.x p s * (jet (G.layer p) 1 (v Z l.e) (v Z l.e^2)).val (t-s)
  have e (p : I) : omitFactor G.x p s * ((G.rep f).row p).val (t-s) =
      if p = l.site (G.layer p) then u p else 0 := by
    obtain ⟨hn,hx,hy⟩ := m.data p
    dsimp only [f,Grid.rep]
    rw [hn,hx,hy]
    split
    · rfl
    · simp [Quad.val,jet]
  rw [hb]
  simp_rw [e]
  rw [split3 G.layer l.site l.layer u]
  simp only [u,l.layer,term]

theorem Mask.product (m : l.Mask (tags r) a b) (s t : R) :
    (layout G).edge a b s t * l.threeDen s = 6*z^2 * den G.x s * l.threeDen t := by
  let w := spacing l.e
  let x := G.x (l.site .first)
  have cancelTerm (i : Layer) (v : R) (hv : l.threeDen s = (s - G.x (l.site i)) * v) :
      w^2 * l.term s t i * l.threeDen s =
       den G.x s * (v * (gamma i * z^2 * (coeffB R i * w^2 + coeffA R i*w*(t-s)+(t-s)^2))) := by
    rw [hv, ← factor G.x (l.site i), ← jet_spacing]
    unfold term w
    ring
  have e0 := cancelTerm .first ((s-G.x (l.site .second))*(s-G.x (l.site .third)))
    (by unfold threeDen; ring)
  have e1 := cancelTerm .second ((s-G.x (l.site .first))*(s-G.x (l.site .third)))
    (by unfold threeDen; ring)
  have e2 := cancelTerm .third ((s-G.x (l.site .first))*(s-G.x (l.site .second)))
    (by unfold threeDen; ring)
  have main : w^2 * (6*z^2) * l.threeDen s +
      (t-s) * (((s-G.x (l.site .second))*(s-G.x (l.site .third))) *
        (2*z^2*(3*w^2+(-4)*w*(t-s)+(t-s)^2)) +
      ((s-G.x (l.site .first))*(s-G.x (l.site .third))) *
        ((-3)*z^2*((-2)*w^2+(-1)*w*(t-s)+(t-s)^2)) +
      ((s-G.x (l.site .first))*(s-G.x (l.site .second))) *
        (1*z^2*(6*w^2+5*w*(t-s)+(t-s)^2))) = w^2*(6*z^2)*l.threeDen t := by
    unfold threeDen
    rw [l.spacings.1, l.spacings.2]
    exact product_ring x w s t (z^2)
  simp only [gamma,coeffA,coeffB] at e0 e1 e2
  apply mul_left_cancel₀ (pow_ne_zero 2 (spacing_ne l.e))
  rw [m.expand_edge]
  change w^2 * _ = w^2 * _
  linear_combination (t-s)*e0 + (t-s)*e1 + (t-s)*e2 + den G.x s * main

end Line
end UnitDistance.Model
