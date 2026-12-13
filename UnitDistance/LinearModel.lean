import UnitDistance.MaskSpan

/-! A rational linear map to bivariate functions with values in K[[z]].
All denominators have been cleared by the same factor as in the cube model. -/
noncomputable section
namespace UnitDistance.SpanModel
open Model Model.Spec Cleared Polynomial
variable {r : ℕ} {I : Type}

def moment (a : Label r → K) : (Label r → ℚ) →ₗ[ℚ] K where
  toFun w := ∑ k, (w k : K) * a k
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply,RingHom.id_apply,Rat.smul_def,Rat.cast_id,Rat.cast_mul,
      Finset.mul_sum,mul_assoc]

def shifted (w : Label r → ℚ) : ℚ[X] := ∑ k, C (w k) * X ^ (lab r).e k

theorem read_coeff (w : Label r → ℚ) (k : Label r) :
    (shifted w).coeff ((lab r).e k) = w k := by
  rw [shifted,finset_sum_coeff,Finset.sum_eq_single k]
  · simp
  · intro j _ ne
    simp [(lab r).inj.ne ne.symm]
  · simp

theorem moment_x (w : Label r → ℚ) : moment (lab r).u w =
    algebraMap ℚ[X] K (shifted w) / Z^(lab r).m := by
  have cast (q : ℚ) : algebraMap ℚ[X] K (C q) = (q : K) :=
    DFunLike.congr_fun (RingHom.ext_rat ((algebraMap ℚ[X] K).comp C) (Rat.castHom K)) q
  change (∑ k, (w k : K) * (lab r).u k) = _
  rw [shifted,map_sum,div_eq_mul_inv,Finset.sum_mul]
  simp only [Labels.u,map_mul,map_pow,cast,Z,div_eq_mul_inv,mul_assoc]

theorem moment_injective (r : ℕ) : Function.Injective (moment (lab r).u) := by
  intro a b h
  rw [moment_x,moment_x] at h
  have e := RatFunc.algebraMap_injective ℚ
    ((div_left_inj' (Z_indeterminate.powerNe (lab r).m)).mp h)
  funext k
  rw [← read_coeff a k,← read_coeff b k,e]

theorem smul_R (c : ℚ) (x : R) : c • x = ι (c : K) * x := by
  rw [Algebra.smul_def,RingHom.ext_rat (algebraMap ℚ R) (ι.comp (Rat.castHom K))]
  rfl

variable [Fintype I]
def raw (G : Grid r I) (w : W r I) : Data I :=
  ⟨(letterSum G .first (fun _ => 1) w : K),
   fun p => (classSum p .first w : K),fun p => moment (lab r).u (w p),
   fun p => moment (lab r).w (w p)⟩

theorem raw_add (G : Grid r I) (w v : W r I) (p : I) (t : R) :
    ((G.rep (raw G (w+v))).row p).val t =
    ((G.rep (raw G w)).row p).val t + ((G.rep (raw G v)).row p).val t := by
  simp only [Grid.rep,raw,jet,Quad.val,Pi.add_apply,map_add,Rat.cast_add]
  ring

theorem raw_smul (G : Grid r I) (w : W r I) (c : ℚ) (p : I) (t : R) :
    ((G.rep (raw G (c • w))).row p).val t =
    ι (c : K) * ((G.rep (raw G w)).row p).val t := by
  have hm (a : Label r → K) : moment a ((c • w) p) = (c:K) * moment a (w p) := by
    change moment a (c • (w p)) = _
    exact ((moment a).map_smul c (w p)).trans (Rat.smul_def c _)
  simp only [Grid.rep,raw,jet,Quad.val,hm,map_smul,Rat.smul_def,Rat.cast_id,Rat.cast_mul,map_mul]
  ring

variable [DecidableEq I]
def repMap (G : Grid r I) : W r I →ₗ[ℚ] FF where
  toFun w := num G.x (G.rep (raw G w))
  map_add' u v := by
    funext s t
    simp only [Pi.add_apply,num,raw_add,mul_add,Finset.sum_add_distrib]
    simp only [Grid.rep,raw,map_add,Rat.cast_add]
    ring
  map_smul' c u := by
    funext s t
    simp only [Pi.smul_apply,RingHom.id_apply,smul_R,num,raw_smul]
    have h (p) : omitFactor G.x p s * (ι (c : K) *
        ((G.rep (raw G u)).row p).val (t-s)) = ι (c : K) *
        (omitFactor G.x p s * ((G.rep (raw G u)).row p).val (t-s)) := by ring
    simp only [h,← Finset.mul_sum]
    simp only [Grid.rep,raw,map_smul,Rat.smul_def,Rat.cast_id,Rat.cast_mul,map_mul]
    ring

theorem rep_injective (G : Grid r I) : Function.Injective (repMap G) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  funext p
  have hd := detect G.inj (G.rep (raw G w)) p (fun t => congrFun (congrFun hw (G.x p)) t)
  apply moment_injective r
  change moment (lab r).u (w p) = moment (lab r).u 0
  rw [map_zero]
  exact ((jet_dead _ _ _ _).mp hd).2.1

def binaryArray (a : Vertex r I) : W r I := fun p k => if a p k then 1 else 0

omit [Fintype I] [DecidableEq I] in
theorem bit_cast (a : Vertex r I) (p : I) (k : Label r) :
    (binaryArray a p k : K) = bit (a p k) := by simp [binaryArray,bit,apply_ite]

omit [Fintype I] [DecidableEq I] in
theorem diff_cast (a b : Vertex r I) (p : I) (k : Label r) :
    ((binaryArray b - binaryArray a) p k : K) = diffBit a b p k := by
  simp only [Pi.sub_apply,Rat.cast_sub,bit_cast,diffBit]

omit [Fintype I] [DecidableEq I] in
theorem class_cast (a : Vertex r I) (p : I) (i : Layer) :
    (classSum p i (binaryArray a) : K) = mass (tags r) (a p) i := by
  rw [class_eval,mass,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  split
  · exact bit_cast _ _ _
  · simp

omit [DecidableEq I] in
theorem total_cast (G : Grid r I) (a : Vertex r I) :
    (letterSum G .first (fun _ => 1) (binaryArray a) : K) = (layout G).T a := by
  rw [letterSum,collect_eval,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only [layout,design]
  split <;> simp [class_cast]

omit [DecidableEq I] in
theorem raw_delta (G : Grid r I) (a b : Vertex r I) :
    raw G (binaryArray b - binaryArray a) = (layout G).delta a b := by
  simp only [raw,Scheme.delta,map_sub,Rat.cast_sub,Pi.sub_apply,total_cast,class_cast]
  have mx (v : Vertex r I) (p : I) : moment (lab r).u (binaryArray v p) = (lab r).sx (v p) := by
    rw [Labels.sx_sum]
    change (∑ k, (binaryArray v p k : K) * _) = _
    simp only [bit_cast]
  have my (v : Vertex r I) (p : I) : moment (lab r).w (binaryArray v p) = (lab r).sy (v p) := by
    rw [Labels.sy_sum]
    change (∑ k, (binaryArray v p k : K) * _) = _
    simp only [bit_cast]
  simp only [mx,my]
  rfl

theorem bit_difference (G : Grid r I) (a b : Vertex r I) :
    repMap G (binaryArray b - binaryArray a) = (layout G).edge a b := by
  change num G.x (G.rep (raw G _)) = _
  rw [raw_delta]
  rfl

end UnitDistance.SpanModel
