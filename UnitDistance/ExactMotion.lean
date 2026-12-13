import UnitDistance.RecoverLine

/-! A second translation preserves general position and removes all accidental
unit distances between different classes. -/
noncomputable section
namespace UnitDistance.Model.Spec
open Filter Polynomial
open scoped ComplexConjugate

theorem keep_nonzero (u d : ℂ) (hu : u ≠ 0) :
    ∀ᶠ n : ℕ in cofinite, u + d*n ≠ 0 := by
  have hn : C u + C d * X ≠ (0 : ℂ[X]) := by
    intro h
    apply hu
    simpa using congrArg (eval 0) h
  simpa using poly_avoid _ hn

theorem keep_area (u v d e : ℂ) (hd : conj d = d) (he : conj e = e)
    (hu : det u v ≠ 0) :
    ∀ᶠ n : ℕ in cofinite, det (u+d*n) (v+e*n) ≠ 0 := by
  filter_upwards [keep_nonzero _ ((u-conj u)*e+(conj v-v)*d) hu] with n hn
  convert hn using 1
  simp only [det,map_add,map_mul,map_natCast,hd,he]
  ring

theorem lose_unit (u d : ℂ) (hd : conj d = d) (hne : d ≠ 0) :
    ∀ᶠ n : ℕ in cofinite, ¬UnitVec (u+d*n) := by
  let f : ℂ[X] := C (u*conj u-1) + C (d*(u+conj u))*X^1 + C (d^2)*X^2
  have nf : f ≠ 0 := by
    intro h
    have k := congrArg (fun p : ℂ[X] => p.coeff 2) h
    simp only [f,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_zero] at k
    norm_num [hne] at k
  filter_upwards [poly_avoid f nf] with n hn
  intro h
  apply hn
  simp only [f,eval_add,eval_mul,eval_C,eval_pow,eval_X,pow_one]
  simp only [UnitVec,map_add,map_mul,map_natCast,hd] at h
  linear_combination h

theorem clear_cross {A J : Type} [Finite A] [Finite J] (p : A → ℂ) (cl : A → J)
    (hp : Function.Injective p) (rp : ∀ a, Gaussian (p a))
    (gp : ∀ a b c, b ≠ a → c ≠ a → c ≠ b → area (p a) (p b) (p c) ≠ 0) :
    ∃ q : A → ℂ, Function.Injective q ∧ (∀ a, Gaussian (q a)) ∧
      (∀ a b c, b ≠ a → c ≠ a → c ≠ b → area (q a) (q b) (q c) ≠ 0) ∧
      (∀ a b, cl a = cl b → q b - q a = p b - p a) ∧
      ∀ a b, UnitVec (q b - q a) → cl a = cl b := by
  classical
  letI := Fintype.ofFinite J
  let j (a : A) := (Fintype.equivFin J (cl a)).val
  let d (a b : A) := (j b : ℂ) - j a
  let q (n : ℕ) (a : A) := p a + (j a : ℂ)*n
  have eq (n a b) : q n b - q n a = p b - p a + d a b*n := by unfold q d; ring
  have real (a b) : conj (d a b) = d a b := by simp [d]
  have hi : ∀ᶠ n : ℕ in cofinite, ∀ a b, b ≠ a → q n b - q n a ≠ 0 := by
    simp only [eventually_all,eq]
    exact fun a b h => keep_nonzero _ _ (sub_ne_zero.mpr (hp.ne h))
  have hg : ∀ᶠ n : ℕ in cofinite, ∀ a b c, b ≠ a → c ≠ a → c ≠ b →
      area (q n a) (q n b) (q n c) ≠ 0 := by
    simp only [eventually_all,area,eq]
    exact fun a b c h k l => keep_area _ _ _ _ (real a b) (real a c) (gp a b c h k l)
  have hu : ∀ᶠ n : ℕ in cofinite, ∀ a b, cl a ≠ cl b → ¬UnitVec (q n b-q n a) := by
    simp only [eventually_all,eq]
    intro a b h
    apply lose_unit _ _ (real a b)
    intro he
    have hj : j b = j a := Nat.cast_injective (sub_eq_zero.mp he : (j b : ℂ) = j a)
    exact h ((Fintype.equivFin J).injective (Fin.ext hj.symm))
  obtain ⟨n,inj,good,un⟩ := (hi.and (hg.and hu)).exists
  refine ⟨q n,?_,fun a => (rp a).add ((Gaussian.nat _).mul (Gaussian.nat _)),good,?_,?_⟩
  · exact fun a b he => by_contra fun ne => inj b a ne (sub_eq_zero.mpr he)
  · intro a b h
    simp [eq,d,j,h]
  · exact fun a b h => by_contra fun hn => un a b hn h

end UnitDistance.Model.Spec
