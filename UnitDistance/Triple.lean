import UnitDistance.GridRoots
import UnitDistance.Binary

/-! The two algebraic inputs for a triple of binary vertices.
Agreement of a pair at one active site propagates throughout a layer.
If one pair agrees throughout a layer then that layer has at most two
active sites, provided the total count is constant on that pair. -/
noncomputable section
namespace UnitDistance.Model
open Cleared
abbrev Cube (I L : Type) := I → L → Bool
structure Scheme (r : ℕ) (I L : Type) where
  G : Grid r I
  A : Labels L
  N : (L → Bool) → K
  T : Cube I L → K

variable {r : ℕ} {I L : Type}

def Moves (a b c : Cube I L) (p : I) : Prop := b p ≠ a p ∨ c p ≠ a p

def Agrees (G : Grid r I) (i : Layer) (a b : Cube I L) : Prop :=
  ∀ p, G.layer p = i → b p = a p

def ThreeIn (G : Grid r I) (i : Layer) (V : I → Prop) : Prop :=
  ∃ p q s, p ≠ q ∧ p ≠ s ∧ q ≠ s ∧ G.layer p = i ∧ G.layer q = i ∧ G.layer s = i ∧
    V p ∧ V q ∧ V s

namespace Scheme
variable [Fintype L] (S : Scheme r I L)

def delta (a b : Cube I L) : Data I :=
  ⟨S.T b - S.T a, fun p => S.N (b p) - S.N (a p),
    fun p => S.A.sx (b p) - S.A.sx (a p), fun p => S.A.sy (b p) - S.A.sy (a p)⟩

theorem X_zero (a b : Cube I L) (p : I) : (S.delta a b).X p = 0 ↔ b p = a p :=
  sub_eq_zero.trans S.A.sx_inj.eq_iff

theorem moves_iff (a b c : Cube I L) (p : I) :
    Moves a b c p ↔ active (xy (S.delta a b) (S.delta a c) p) := by
  simp only [Moves, active, xy, ne_eq, X_zero]

variable [Fintype I] [DecidableEq I]

def edge (a b : Cube I L) := num S.G.x (S.G.rep (S.delta a b))
def Flat (a b c : Cube I L) : Prop := Swapped S.G.x (S.G.rep (S.delta a b)) (S.G.rep (S.delta a c))

theorem edge_sub (a b c : Cube I L) (s t : R) :
    S.edge b c s t = S.edge a c s t - S.edge a b s t := by
  unfold edge num
  have base : (S.G.rep (S.delta b c)).base =
      (S.G.rep (S.delta a c)).base - (S.G.rep (S.delta a b)).base := by
    simp only [Grid.rep, delta, map_sub]
    ring
  have rows (p : I) (d : R) : ((S.G.rep (S.delta b c)).row p).val d =
      ((S.G.rep (S.delta a c)).row p).val d - ((S.G.rep (S.delta a b)).row p).val d := by
    simp only [Grid.rep, delta, jet, Quad.val, map_sub]
    ring
  simp only [base, rows, mul_sub, Finset.sum_sub_distrib]
  ring

theorem flat_swap {a b c : Cube I L} (h : S.Flat a b c) : S.Flat a c b := by
  intro s t
  exact sub_eq_zero.mpr (sub_eq_zero.mp (h s t)).symm

theorem flat_turn {a b c : Cube I L} (h : S.Flat a b c) : S.Flat b a c := by
  intro s t
  have z (u v) : S.edge a a u v = 0 :=
    by simpa using S.edge_sub a a a u v
  change S.edge b a s t * S.edge b c t s - S.edge b c s t * S.edge b a t s = 0
  rw [S.edge_sub a b a, S.edge_sub a b c, S.edge_sub a b c, S.edge_sub a b a, z, z]
  have hh : S.edge a b s t * S.edge a c t s - S.edge a c s t * S.edge a b t s = 0 := h s t
  apply neg_eq_zero.mp
  convert hh using 1
  ring

theorem edge_separates {a b : Cube I L} (h : ∀ s t, S.edge a b s t = 0) : b = a := by
  funext p
  apply (S.X_zero _ _ _).mp
  have hd := detect S.G.inj (S.G.rep (S.delta a b)) p (h _)
  exact ((jet_dead _ _ _ _).mp hd).2.1

theorem missing_pair {a b c : Cube I L} (h : S.Flat a b c)
    {p q : I} (hpq : p ≠ q) (he : S.G.layer p = S.G.layer q)
    (hp : Moves a b c p) (hq : Moves a b c q) :
    Agrees S.G (S.G.layer p) a b ∨ Agrees S.G (S.G.layer p) a c ∨
      Agrees S.G (S.G.layer p) b c := by
  have hp' := (S.moves_iff a b c p).mp hp
  have hy := (sameLayerOfIdentity S.G _ _ h hpq he hp' ((S.moves_iff _ _ _ q).mp hq)).1.2.2
  obtain ⟨lam,hy1,hy2⟩ := hy
  have cross : (S.delta a b).X p * (S.delta a c).Y p -
      (S.delta a c).X p * (S.delta a b).Y p = 0 := by
    dsimp only [yy, xy] at hy1 hy2
    rw [hy1,hy2]; ring
  have link (j : I) (e : S.G.layer j = S.G.layer p) :
      ∃ k : K, (S.delta a b).X j = k * (S.delta a b).X p ∧
        (S.delta a c).X j = k * (S.delta a c).X p := by
    by_cases eq : p = j
    · subst j; exact ⟨1, by simp⟩
    by_cases m : Moves a b c j
    · exact (sameLayerOfIdentity S.G _ _ h eq e.symm hp' ((S.moves_iff _ _ _ j).mp m)).2.2.1
    · simp only [Moves, not_or, not_not] at m
      exact ⟨0, by simp [delta,m.1,m.2]⟩
  rcases S.A.binary (a p) (b p) (c p) cross with e|e|e
  · left
    intro j hj
    obtain ⟨k,u,_⟩ := link j hj
    apply (S.X_zero a b j).mp
    rw [u,(S.X_zero a b p).mpr e,mul_zero]
  · right; left
    intro j hj
    obtain ⟨k,_,v⟩ := link j hj
    apply (S.X_zero a c j).mp
    rw [v,(S.X_zero a c p).mpr e,mul_zero]
  · right; right
    intro j hj
    obtain ⟨k,u,v⟩ := link j hj
    dsimp only [delta] at u v
    rw [e] at u
    exact S.A.sx_inj (sub_left_inj.mp (v.trans u.symm))

theorem absent_bound {a b c : Cube I L} (h : S.Flat a b c)
    (hc : c ≠ a) (ht : S.T c = S.T a) {i : Layer} (he : Agrees S.G i a c)
    (three : ThreeIn S.G i (Moves a b c)) : False := by
  obtain ⟨p,q,s,hpq,hps,hqs,ep,eq,es,hp,hq,hs⟩ := three
  have atSite (j : I) (ej : S.G.layer j = i) (hj : Moves a b c j) :
      (S.delta a b).X j ≠ 0 ∧ (S.delta a c).X j = 0 :=
    ⟨mt (S.X_zero a b j).mp (hj.resolve_right (not_not.mpr (he j ej))),
      (S.X_zero a c j).mpr (he j ej)⟩
  have nz : ∃ j, (S.delta a c).X j ≠ 0 := by
    by_contra! hn
    exact hc (funext fun j => (S.X_zero _ _ _).mp (hn j))
  refine grid_root_bound S.G _ _ h (sub_eq_zero.mpr ht) nz ?_ hpq hps hqs
    (atSite p ep hp) (atSite q eq hq) (atSite s es hs)
  intro j hj
  simp [(S.X_zero _ _ _).mp hj, delta]

end Scheme
end UnitDistance.Model
