import UnitDistance.Multiplicity

noncomputable section
namespace UnitDistance.Cases
open Model Cleared SpanModel
variable {I : Type} {r : ℕ} {f g : Data I} {v : Vec K}

def totals (f g : Data I) : Vec K := (f.total,g.total)

def project (v : Vec K) (f g : Data I) : Data I :=
  ⟨wedge v (totals f g),fun p => wedge v (nn f g p),
    fun p => wedge v (xy f g p),fun p => wedge v (yy f g p)⟩

theorem projected_row (G : Grid r I) (v : Vec K) (f g : Data I) (p : I) (d : R) :
    ((G.rep (project v f g)).row p).val d =
    ι v.1 * ((G.rep g).row p).val d - ι v.2 * ((G.rep f).row p).val d := by
  simp only [project,Grid.rep,Quad.val,jet,wedge,nn,xy,yy,map_sub,map_mul]
  ring

theorem wedge_zero {u : Vec K} (h : onLine v u) : wedge v u = 0 :=
  cross_zero (self_line v) h

variable [Fintype I] [DecidableEq I] {G : Grid r I}

theorem projected_num (G : Grid r I) (v : Vec K) (f g : Data I) (s t : R) :
    num G.x (G.rep (project v f g)) s t =
    ι v.1 * num G.x (G.rep g) s t - ι v.2 * num G.x (G.rep f) s t := by
  have e (p) : omitFactor G.x p s * ((G.rep (project v f g)).row p).val (t-s) =
      ι v.1 * (omitFactor G.x p s * ((G.rep g).row p).val (t-s)) -
      ι v.2 * (omitFactor G.x p s * ((G.rep f).row p).val (t-s)) := by
    rw [projected_row]; ring
  simp only [num,e,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Grid.rep,project,totals,wedge,map_sub,map_mul]
  ring

theorem aligned_root (bad : Swapped G.x (G.rep f) (G.rep g)) {p : I}
    (hp : active (xy f g p)) (ha : Aligned f g v p) :
    Root G.x (G.rep (project v f g)) p := by
  letI : Infinite R := Infinite.of_injective (fun n : ℕ => (n:R)) Nat.cast_injective
  have dead : Dead ((G.rep (project v f g)).row p) :=
    (jet_dead _ _ _ _).mpr ⟨wedge_zero ha.1,wedge_zero ha.2.1,wedge_zero ha.2.2⟩
  rcases hp with h|h
  · have H : Swapped G.x (G.rep f) (G.rep (project v f g)) := by
      intro s t
      rw [projected_num,projected_num]
      linear_combination ι v.1 * bad s t
    exact one_root G.inj H (fun z => h ((jet_dead _ _ _ _).mp z).2.1) dead
  · have H : Swapped G.x (G.rep g) (G.rep (project v f g)) := by
      intro s t
      rw [projected_num,projected_num]
      linear_combination ι v.2 * bad s t
    exact one_root G.inj H (fun z => h ((jet_dead _ _ _ _).mp z).2.1) dead

theorem aligned_counts (bad : Swapped G.x (G.rep f) (G.rep g)) (nc : NoDirection f g)
    (hv : active v) (s : Finset I) (hs : ∀ p ∈ s, active (xy f g p) ∧ Aligned f g v p) :
    s.card ≤ 3 ∧ (onLine v (totals f g) → s.card ≤ 2) ∧
      (onLine v (totals f g) → (∀ p, onLine v (nn f g p)) → s.card ≤ 1) := by
  have nz : ¬∀ p, Dead ((G.rep (project v f g)).row p) := by
    intro all
    apply nc v
    intro p
    have h := (jet_dead _ _ _ _).mp (all p)
    exact ⟨onLineOfWedge hv h.2.1,onLineOfWedge hv h.2.2⟩
  have counts := root_counts G.inj nz s (fun p hp => aligned_root bad (hs p hp).1 (hs p hp).2)
  have hb (h : onLine v (totals f g)) : (G.rep (project v f g)).base = 0 := by
    simp [Grid.rep,project,wedge_zero h]
  refine ⟨counts.1,fun h => counts.2.1 (hb h),fun h ha => counts.2.2 (hb h) ?_⟩
  intro i
  simp [Grid.rep,project,jet,wedge_zero (ha i)]

theorem total_direction (bad : Swapped G.x (G.rep f) (G.rep g))
    (h : active (totals f g)) (p : I) : onLine (totals f g) (nn f g p) := by
  letI : Infinite R := Infinite.of_injective (fun n : ℕ => (n:R)) Nat.cast_injective
  have e := diagonal_counts G.inj bad p
  simp only [Grid.rep,jet,gamma_B] at e
  have hz : 6*z^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 z_ne)
  have eq := remove_scale hz e
  apply onLineOfWedge h
  apply (show Function.Injective ι from PowerSeries.C_injective)
  simp only [wedge,totals,nn,map_sub,map_mul,map_zero]
  linear_combination eq

end UnitDistance.Cases
