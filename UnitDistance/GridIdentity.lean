import UnitDistance.Numerator
import Mathlib.Tactic.NormNum

/-! Connect the concrete local model to equation (4).
Multiplying F by 6 z² times the product of all (s - x_p) removes h = 1/z
as well as the site denominators.  The numbers 2,-3,1 are 6/B_i. -/
noncomputable section
namespace UnitDistance.Model
open Cleared

def gamma : Layer → R
  | .first => 2
  | .second => -3
  | .third => 1

theorem gamma_B (i : Layer) : gamma i * coeffB R i = 6 := by
  cases i <;> norm_num [gamma, coeffB]

theorem gamma_ne (i : Layer) : gamma i ≠ 0 := by
  cases i <;> norm_num [gamma]

def jet (i : Layer) (n a b : K) : Quad R :=
  ⟨gamma i * coeffB R i * z^2 * ι n,
   gamma i * coeffA R i * z * (ι n + z * ι a),
   gamma i * (ι n + 2*z*ι a + z^2*ι b)⟩

theorem jet_val (i : Layer) (n a b : K) (r d : R) (h : d = z*r) :
    (jet i n a b).val d = gamma i * z^2 *
    ((coeffB R i + coeffA R i*r + r*r)*ι n + d*(coeffA R i+2*r)*ι a + d*d*ι b) := by
  rw [h]
  unfold jet Quad.val
  dsimp only
  ring

variable {r : ℕ} {I : Type}

structure Grid (r : ℕ) (I : Type) where
  coords : List (Coord r)
  nodup : coords.Nodup
  word : I → Coord r → Letter
  layer : I → Layer
  diff : ∀ {p q}, p ≠ q → ∃ e ∈ coords, word p e ≠ word q e
  equalCounts : ∀ {p q}, layer p = layer q → ∀ j,
    (coords.map (word p)).count j = (coords.map (word q)).count j

structure Data (I : Type) where
  total : K
  N : I → K
  X : I → K
  Y : I → K

def Grid.x (G : Grid r I) (p : I) := pos G.coords (G.word p)
def Grid.rep (G : Grid r I) (f : Data I) : Rep I R :=
  ⟨6*z^2*ι f.total, fun p => jet (G.layer p) (f.N p) (f.X p) (f.Y p)⟩

theorem Grid.inj (G : Grid r I) : Function.Injective G.x :=
  fun _ _ h => Classical.byContradiction fun hpq => pos_ne _ G.nodup _ _ (G.diff hpq) h

theorem counts (xs : List (Entry K R)) (f : Entry K R → Letter) (j : Letter) :
    count f j xs = (xs.map f).count j := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases he : f a = j <;> simp [count, ih, he]

theorem Grid.same (G : Grid r I) {p q : I} (he : G.layer p = G.layer q) :
    sameCounts (gridEntries Z G.coords (G.word p) (G.word q) recip) := by
  intro j
  rw [counts, counts]
  simp only [gridEntries, List.map_map, Function.comp_def]
  exact G.equalCounts he j

def xy (f g : Data I) (p : I) : Vec K := (f.X p, g.X p)
def nn (f g : Data I) (p : I) : Vec K := (f.N p, g.N p)
def yy (f g : Data I) (p : I) : Vec K := (f.Y p, g.Y p)

def Aligned (f g : Data I) (a : Vec K) (p : I) : Prop :=
  onLine a (nn f g p) ∧ onLine a (xy f g p) ∧ onLine a (yy f g p)

variable [Fintype I] [DecidableEq I]

theorem remove_scale {k a b c e : R} (hk : k ≠ 0)
    (h : k*a * (k*b) - k*c * (k*e) = 0) : a*b - c*e = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero hk hk)
  rw [mul_zero]
  convert h using 1
  ring

theorem sameLayerOfIdentity (G : Grid r I) (f g : Data I)
    (bad : Swapped G.x (G.rep f) (G.rep g)) {p q : I}
    (hpq : p ≠ q) (he : G.layer p = G.layer q)
    (hp : active (xy f g p)) (hq : active (xy f g q)) :
    Aligned f g (xy f g p) p ∧ Aligned f g (xy f g p) q := by
  let es := gridEntries Z G.coords (G.word p) (G.word q) recip
  let u := rho (es.map (summand scalars))
  let d := G.x q - G.x p
  have hd : d = z*u := by
    have hh := poleSub scalars z es
    dsimp only [es] at hh
    rw [left_pos, right_pos] at hh
    exact hh
  have hn : -d = z*(-u) := by rw [hd, mul_neg]
  ·
    suffices active (xy f g p) ∧ onLine (xy f g p) (nn f g p) ∧
        onLine (xy f g p) (xy f g p) ∧ onLine (xy f g p) (yy f g p) ∧
        Aligned f g (xy f g p) q by
      exact ⟨⟨this.2.1, this.2.2.1, this.2.2.2.1⟩, this.2.2.2.2⟩
    apply sameLayerGrid integral scalars Z_indeterminate z eval_z z_ne _ G.nodup
      _ _ (G.diff hpq) recip (fun e _ => unit_recip e) (G.same he)
      (G.layer p) _ _ _ _ _ _ hp hq
    dsimp only
    rw [left_pos, right_pos]
    have H := two_poles G.inj bad hpq
    dsimp only [Grid.rep] at H
    rw [← he, jet_val _ _ _ _ u d hd, jet_val _ _ _ _ (-u) (-d) hn,
      jet_val _ _ _ _ u d hd, jet_val _ _ _ _ (-u) (-d) hn] at H
    have m := mul_ne_zero (gamma_ne (G.layer p)) (pow_ne_zero 2 z_ne)
    exact remove_scale m H

end UnitDistance.Model
