import UnitDistance.Rectangle

/-! Local data for a mask and the spacings of the three poles. -/
noncomputable section
namespace UnitDistance.Model

variable {I : Type} {r : ℕ}

theorem split3 [Fintype I] [DecidableEq I] (cls : I → Layer) (s : Layer → I)
    (hs : ∀ i, cls (s i) = i) (f : I → R) :
    (∑ p, if p = s (cls p) then f p else 0) = f (s .first) + f (s .second) + f (s .third) := by
  classical
  have single (i) : (∑ p, if p = s i then f p else 0) = f (s i) := by simp
  rw [← single .first, ← single .second, ← single .third, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have ne (i) (h : cls p ≠ i) : p ≠ s i := fun e => h ((congrArg cls e).trans (hs i))
  cases e : cls p
  · simp [ne .second (by simp [e]), ne .third (by simp [e])]
  · simp [ne .first (by simp [e]), ne .third (by simp [e])]
  · simp [ne .first (by simp [e]), ne .second (by simp [e])]

def layout (G : Grid r I) [Fintype I] := design G (lab r) (tags r)

namespace Line
variable {G : Grid r I} {l : Line G} {a b : Cube I (Label r)}

def spacing (e : Coord r) : R := z * recip e

theorem spacing_eq (e : Coord r) : (1+z*ι (v Z e))*spacing e = z := by
  unfold spacing
  rw [mul_left_comm, show (1+z*ι (v Z e))*recip e = 1 from unit_recip e, mul_one]

theorem spacing_ne (e : Coord r) : spacing e ≠ 0 := by
  intro h
  have eq := spacing_eq e
  rw [h,mul_zero] at eq
  exact z_ne eq.symm

theorem pos_split (l : Line G) (i : Layer) :
    G.x (l.site i) = ι (weight K (G.word (l.site i) l.e)) * spacing l.e +
        pos (G.coords.erase l.e) (G.word (l.site .first)) := by
  have perm := List.perm_cons_erase l.mem
  let f := fun e => z * ι (weight K (G.word (l.site i) e)) * recip e
  change (G.coords.map f).sum = _
  rw [(perm.map f).sum_eq, List.map_cons,List.sum_cons]
  have eq : (G.coords.erase l.e).map f =
      (G.coords.erase l.e).map (fun e => z * ι (weight K (G.word (l.site .first) e)) * recip e) := by
    apply List.map_congr_left
    intro e he
    have h : e ≠ l.e := fun h => G.nodup.not_mem_erase (h ▸ he)
    dsimp [f]
    rw [l.outside i .first e (List.mem_of_mem_erase he) h]
  rw [eq]
  unfold f spacing pos
  ring

theorem spacings (l : Line G) :
    G.x (l.site .second) = G.x (l.site .first) + spacing l.e ∧
    G.x (l.site .third) = G.x (l.site .first) + 3 * spacing l.e := by
  have ht : ι 3 = 3 := by rw [show (3:K) = 1+1+1 by ring,map_add,map_add,map_one]; ring
  rw [l.pos_split .first, l.pos_split .second, l.pos_split .third,
    l.fill.1, l.fill.2.1, l.fill.2.2]
  simp only [weight,map_zero,map_one,ht]
  constructor <;> ring

variable [DecidableEq I]

theorem Mask.weighted (m : l.Mask (tags r) a b) (p : I) (f : Label r → K) :
    (∑ k, bit (b p k) * f k) - (∑ k, bit (a p k) * f k) =
      if p = l.site (G.layer p) then sum3 (tags r) l.e f else 0 := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, ← show ∀ k, diffBit a b p k = bit (b p k) - bit (a p k) from fun _ => rfl, m p]
  split
  · rename_i hp
    simp only [and_iff_right hp, ite_mul, one_mul, zero_mul]
    apply (show Function.Injective ι from PowerSeries.C_injective)
    rw [map_sum]
    simp only [apply_ite ι, map_zero, sum3, map_add]
    exact split3 (tags r).cls ((tags r).tag l.e) ((tags r).belongs l.e) (fun k => ι (f k))
  · rename_i hp
    simp [hp]

variable [Fintype I]

theorem Mask.data (m : l.Mask (tags r) a b) (p : I) :
    let f := (layout G).delta a b
    f.N p = (if p = l.site (G.layer p) then 1 else 0) ∧
    f.X p = (if p = l.site (G.layer p) then v Z l.e else 0) ∧
    f.Y p = (if p = l.site (G.layer p) then v Z l.e ^ 2 else 0) := by
  refine ⟨m.mass_diff p .first, ?_, ?_⟩
  · change (lab r).sx _ - (lab r).sx _ = _
    rw [Labels.sx_sum,Labels.sx_sum,m.weighted, sum_u]
  · change (lab r).sy _ - (lab r).sy _ = _
    rw [Labels.sy_sum,Labels.sy_sum,m.weighted, sum_w]

theorem Mask.total_one (m : l.Mask (tags r) a b) : ((layout G).delta a b).total = 1 :=
  ((m.balanced (lab r)).layers .first).symm.trans (m.layer_diff .first)

end Line
end UnitDistance.Model
