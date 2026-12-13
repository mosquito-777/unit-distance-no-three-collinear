import UnitDistance.Generators

/-! Every scalar occurring in the line formula admits simultaneous
specialization together with its swapped (conjugate) value. -/
noncomputable section
namespace UnitDistance.Model.Spec
open Cleared Filter Polynomial
open scoped ComplexConjugate

theorem regA (i : Layer) : Reg (coeffA R i) := by
  cases i
  · simpa [coeffA] using (Reg.nat 4).neg
  · exact Reg.one.neg
  · simpa [coeffA] using Reg.nat 5

theorem regB (i : Layer) : Reg (coeffB R i) := by
  cases i
  · simpa [coeffB] using Reg.nat 3
  · simpa [coeffB] using (Reg.nat 2).neg
  · simpa [coeffB] using Reg.nat 6

theorem regG (i : Layer) : Reg (gamma i) := by
  cases i
  · simpa [gamma] using Reg.nat 2
  · simpa [gamma] using (Reg.nat 3).neg
  · exact Reg.one

theorem reg_six : Reg (6*z^2) := Reg.mul (by simpa using Reg.nat 6) (reg_z.pow _)

theorem jet_ready (i : Layer) (n x y : K) (hn : Const n) (hx : Const x) (hy : Const y) :
    Ready (fun s t => (jet i n x y).val (t-s)) := by
  have a := (((regG i).mul (regB i)).mul (reg_z.pow 2)).mul hn
  have b := (((regG i).mul (regA i)).mul reg_z).mul (Reg.add hn (reg_z.mul hx))
  have h2 : Reg 2 := by simpa using Reg.nat 2
  have c := (regG i).mul ((Reg.add hn ((h2.mul reg_z).mul hx)).add ((reg_z.pow 2).mul hy))
  have d := Ready.right.sub Ready.left
  exact Ready.add a (d.mul (Ready.add b (d.mul c)))

variable {I : Type} {r : ℕ} [Fintype I] (G : Grid r I)

def normal (G : Grid r I) : FF := fun s _ => 6*z^2 * den G.x s

omit [Fintype I] in
theorem prod_ready (d : Finset I) :
    Ready (fun s _ => ∏ i ∈ d, (s - G.x i)) :=
  Ready.prod d (fun i s _ => s - G.x i) (fun _ => Ready.left.sub (reg_pos _ _))

theorem normal_ready : Ready (normal G) :=
  Ready.mul reg_six (prod_ready G Finset.univ)

omit [Fintype I] in
theorem triple_ready (l : Line G) : Ready (fun s _ => l.threeDen s) :=
  ((Ready.left.sub (reg_pos _ _)).mul (Ready.left.sub (reg_pos _ _))).mul
    (Ready.left.sub (reg_pos _ _))

theorem normal_ne : ¬ ∀ s t, normal G s t = 0 := by
  classical
  letI : Infinite R := Infinite.of_injective (fun n : ℕ => (n : R)) Nat.cast_injective
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset (Finset.univ.image G.x)
  intro h
  apply (mul_ne_zero (mul_ne_zero (show (6:R) ≠ 0 by norm_num) (pow_ne_zero 2 z_ne)) _)
    (h s 0)
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (fun e => hs (Finset.mem_image.mpr ⟨i,hi,e.symm⟩))

theorem triple_ne (l : Line G) : ¬ ∀ s : R, ∀ _ : R, l.threeDen s = 0 := by
  classical
  letI : Infinite R := Infinite.of_injective (fun n : ℕ => (n : R)) Nat.cast_injective
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset (Finset.univ.image G.x)
  have h (i) : s - G.x i ≠ 0 := sub_ne_zero.mpr
    (fun e => hs (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,e.symm⟩))
  exact fun hh => mul_ne_zero (mul_ne_zero (h _) (h _)) (h _) (hh s 0)

theorem total_const (a : Cube I (Label r)) : Const ((layout G).T a) := by
  dsimp only [layout,design]
  apply Const.sum
  intro p
  split
  · exact Const.mass_val _ _ _
  · exact Const.zero

variable [DecidableEq I]

theorem edge_ready (a b : Cube I (Label r)) : Ready ((layout G).edge a b) := by
  let d := (layout G).delta a b
  have hT : Reg (G.rep d).base := reg_six.mul ((total_const G b).sub (total_const G a))
  have hj (p : I) : Ready (fun s t => ((G.rep d).row p).val (t-s)) :=
    jet_ready _ _ _ _ ((Const.mass_val (tags r) (b p) .first).sub (Const.mass_val _ (a p) _))
      ((Const.sx (lab r) (b p)).sub (Const.sx _ (a p)))
      ((Const.sy (lab r) (b p)).sub (Const.sy _ (a p)))
  have he := Ready.sum Finset.univ (fun p s t => omitFactor G.x p s * ((G.rep d).row p).val (t-s))
    (fun p => (prod_ready G (Finset.univ.erase p)).mul (hj p))
  exact ((prod_ready G Finset.univ).mul hT).add ((Ready.right.sub Ready.left).mul he)

end UnitDistance.Model.Spec
