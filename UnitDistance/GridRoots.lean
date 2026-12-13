import UnitDistance.GridIdentity
import UnitDistance.RootBound

noncomputable section
namespace UnitDistance.Model
open Cleared

theorem jet_dead (i : Layer) (n a b : K) :
    Dead (jet i n a b) ↔ n = 0 ∧ a = 0 ∧ b = 0 := by
  have ha : coeffA R i ≠ 0 := (coeffs atZero i).2.2.1
  have hb : coeffB R i ≠ 0 := (coeffs atZero i).2.2.2.1
  have inj (x : K) : ι x = 0 ↔ x = 0 :=
    (show Function.Injective ι from PowerSeries.C_injective).eq_iff' (map_zero _)
  constructor
  · intro H
    rcases H with ⟨h1,h2,h3⟩
    have hn : n = 0 := by simpa [jet, gamma_ne, hb, z_ne, inj] using h1
    have hx : a = 0 := by simpa [jet, gamma_ne, ha, z_ne, hn, inj] using h2
    exact ⟨hn,hx,by simpa [jet, gamma_ne, hn, hx, z_ne, inj] using h3⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp [Dead, jet]

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-- The projection used here is the second difference. It is enough to
reorder three vertices after the binary-coefficient lemma. -/
theorem grid_root_bound (G : Grid r I) (f g : Data I)
    (bad : Swapped G.x (G.rep f) (G.rep g))
    (total : g.total = 0) (nz : ∃ j, g.X j ≠ 0)
    (simple : ∀ j, g.X j = 0 → g.N j = 0 ∧ g.Y j = 0)
    {p q s : I} (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s)
    (hp : f.X p ≠ 0 ∧ g.X p = 0) (hq : f.X q ≠ 0 ∧ g.X q = 0)
    (hs : f.X s ≠ 0 ∧ g.X s = 0) : False := by
  letI : Infinite R := Infinite.of_injective (fun n : ℕ => (n : R)) Nat.cast_injective
  have root (j) (hj : f.X j ≠ 0 ∧ g.X j = 0) : Root G.x (G.rep g) j := by
    apply one_root G.inj bad
    · intro h
      exact hj.1 ((jet_dead _ _ _ _).mp h).2.1
    · have h := simple j hj.2
      exact (jet_dead _ _ _ _).mpr ⟨h.1,hj.2,h.2⟩
  obtain ⟨j,hj⟩ := nz
  have hb : (G.rep g).base = 0 := by simp [Grid.rep, total]
  have h := root_bound G.inj hb hpq hps hqs (root p hp) (root q hq) (root s hs) j
  exact hj ((jet_dead _ _ _ _).mp h).2.1

end UnitDistance.Model
