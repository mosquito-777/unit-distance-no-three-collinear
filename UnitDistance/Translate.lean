import UnitDistance.SpecializedCube

/-! General position by translating entire classes. Each move preserves
global injectivity. A surviving collinear triple must have been collinear
before the move and all its vertices have the same membership flag. -/
noncomputable section
namespace UnitDistance.Model.Spec
open Filter Polynomial
open scoped ComplexConjugate

theorem poly_avoid (p : ℂ[X]) (h : p ≠ 0) :
    ∀ᶠ n : ℕ in cofinite, eval (n:ℂ) p ≠ 0 := by
  rw [eventually_cofinite]
  simp only [not_not]
  exact (finite_setOf_isRoot h).preimage (Nat.cast_injective (R:=ℂ)).injOn

def shift (n : ℕ) : ℂ := n + Complex.I * (n:ℂ)^2

theorem shift_rat (n : ℕ) : Gaussian (shift n) :=
  ⟨n,(n:ℚ)^2, by simp [coord,shift]⟩

theorem shift_miss (v : ℂ) : ∀ᶠ n : ℕ in cofinite, v + shift n ≠ 0 := by
  let p : ℂ[X] := C v + X + C Complex.I * X^2
  have hn : p ≠ 0 := by
    intro h
    have he := congrArg (fun q : ℂ[X] => q.coeff 2) h
    simp [p,coeff_X,Complex.I_ne_zero] at he
  simpa [p,shift,add_assoc] using poly_avoid p hn

theorem shift_line (u v : ℂ) (hu : u ≠ 0) :
    ∀ᶠ n : ℕ in cofinite, det u (v + shift n) ≠ 0 := by
  let p : ℂ[X] := C (det u v) + C (u-conj u)*X^1 + C (-(u+conj u)*Complex.I)*X^2
  have hn : p ≠ 0 := by
    intro h
    have h1 := congrArg (fun q : ℂ[X] => q.coeff 1) h
    have h2 := congrArg (fun q : ℂ[X] => q.coeff 2) h
    simp only [p,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_zero] at h1 h2
    norm_num [Complex.I_ne_zero] at h1 h2
    apply hu
    linear_combination (h1 - h2)/2
  filter_upwards [poly_avoid p hn] with n he
  convert he using 1
  simp only [det,p,shift,map_add,map_natCast,map_mul,map_pow,Complex.conj_I,eval_add,
    eval_mul,eval_C,eval_X,eval_pow,pow_one]
  ring

def area (a b c : ℂ) := det (b-a) (c-a)
theorem cycle (a b c : ℂ) : area a b c = area b c a := by
  simp only [area,det,map_sub];ring

variable {A J : Type} [Finite A]

theorem move_once (p : A → ℂ) (hp : Function.Injective p) (B : A → Prop) :
    ∃ q : A → ℂ, Function.Injective q ∧
      (∀ a, Gaussian (p a) → Gaussian (q a)) ∧
      (∀ a b, (B a ↔ B b) → q b - q a = p b - p a) ∧
      ∀ a b c, b ≠ a → c ≠ a → c ≠ b → area (q a) (q b) (q c) = 0 →
        (B a ↔ B b) ∧ (B a ↔ B c) ∧ area (p a) (p b) (p c) = 0 := by
  classical
  have e : ∀ᶠ n : ℕ in cofinite, ∀ a b, (p b - p a) + shift n ≠ 0 := by
    simp only [eventually_all]
    exact fun _ _ => shift_miss _
  have f : ∀ᶠ n : ℕ in cofinite, ∀ a b c d, b ≠ a →
      det (p b-p a) ((p c-p d)+shift n) ≠ 0 := by
    simp only [eventually_all]
    exact fun _ _ _ _ h => shift_line _ _ (sub_ne_zero.mpr (hp.ne h))
  obtain ⟨n,ne,nl⟩ := (e.and f).exists
  let q := fun a => if B a then p a + shift n else p a
  have eq (a b) (h : B a ↔ B b) : q b - q a = p b - p a := by
    unfold q
    rw [h]
    split <;> ring
  have mix (a b c) (h : b ≠ a) (i : B a ↔ B b) (j : ¬(B a ↔ B c)) :
      area (q a) (q b) (q c) ≠ 0 := by
    unfold area; rw [eq a b i]
    by_cases ha : B a
    · have hc : ¬B c := fun hc => j (iff_of_true ha hc)
      have hv : q c - q a = -((p a - p c)+shift n) := by simp [q,ha,hc]; ring
      rw [hv]
      rw [show ∀ u v, det u (-v) = -det u v by intros; simp only [det,map_neg]; ring]
      exact neg_ne_zero.mpr (nl a b a c h)
    · have hc : B c := Classical.byContradiction fun hc => j (iff_of_false ha hc)
      rw [show q c - q a = (p c - p a)+shift n by simp [q,hc,ha];ring]
      exact nl a b c a h
  refine ⟨q,?_,?_,eq,?_⟩
  · intro a b he
    by_cases ha : B a <;> by_cases hb : B b
    · exact hp (by simpa [q,ha,hb] using he)
    · have h : p a + shift n = p b := by simpa [q,ha,hb] using he
      exact False.elim (ne b a (by rw [show p a-p b+shift n=p a+shift n-p b by ring,h,sub_self]))
    · have h : p b + shift n = p a := by simpa [q,ha,hb] using he.symm
      exact False.elim (ne a b (by rw [show p b-p a+shift n=p b+shift n-p a by ring,h,sub_self]))
    · exact hp (by simpa [q,ha,hb] using he)
  · intro a h; unfold q; split
    · exact h.add (shift_rat n)
    · exact h
  · intro a b c ba ca cb h
    have h1 : (B a ↔ B b) → (B a ↔ B c) :=
      fun e => Classical.byContradiction fun g => mix a b c ba e g h
    have h2 : (B b ↔ B c) → (B b ↔ B a) :=
      fun e => Classical.byContradiction fun g => mix b c a cb e g ((cycle _ _ _).symm.trans h)
    have h3 : (B c ↔ B a) → (B c ↔ B b) :=
      fun e => Classical.byContradiction fun g => mix c a b ca.symm e g ((cycle _ _ _).trans h)
    have hab : B a ↔ B b := by tauto
    exact ⟨hab,h1 hab,by unfold area at h ⊢; rwa [eq a b hab,eq a c (h1 hab)] at h⟩

theorem move_all (p : A → ℂ) (hp : Function.Injective p) (rat : ∀ a, Gaussian (p a))
    (c : A → J) (d : Finset J) :
    ∃ q : A → ℂ, Function.Injective q ∧ (∀ a, Gaussian (q a)) ∧
      (∀ a b, c a = c b → q b - q a = p b - p a) ∧
      ∀ a b e, b ≠ a → e ≠ a → e ≠ b → area (q a) (q b) (q e) = 0 →
        area (p a) (p b) (p e) = 0 ∧ (c a ∈ d → c a = c b ∧ c a = c e) := by
  classical
  induction d using Finset.induction_on with
  | empty => exact ⟨p,hp,rat,fun _ _ _ => rfl, fun _ _ _ _ _ _ h => ⟨h,by simp⟩⟩
  | @insert j d _ ih =>
    obtain ⟨q,hq,rq,eq,gq⟩ := ih
    obtain ⟨w,hw,rw',ew,gw⟩ := move_once q hq (fun a => c a = j)
    refine ⟨w,hw,fun a => rw' a (rq a),fun a b h => (ew a b (by rw [h])).trans (eq a b h),?_⟩
    intro a b e ba ea eb bad
    obtain ⟨ab,ae,h⟩ := gw a b e ba ea eb bad
    obtain ⟨v,u⟩ := gq a b e ba ea eb h
    refine ⟨v,fun ha => ?_⟩
    rcases Finset.mem_insert.mp ha with ha|ha
    · exact ⟨ha.trans (ab.mp ha).symm,ha.trans (ae.mp ha).symm⟩
    · exact u ha

theorem translate (p : A → ℂ) (hp : Function.Injective p) (rat : ∀ a, Gaussian (p a))
    (c : A → J)
    (good : ∀ a b e, c a = c b → c a = c e → b ≠ a → e ≠ a → e ≠ b →
      area (p a) (p b) (p e) ≠ 0) :
    ∃ q : A → ℂ, Function.Injective q ∧ (∀ a, Gaussian (q a)) ∧
      (∀ a b, c a = c b → q b - q a = p b - p a) ∧
      ∀ a b e, b ≠ a → e ≠ a → e ≠ b → area (q a) (q b) (q e) ≠ 0 := by
  classical
  obtain ⟨q,hq,rq,eq,gq⟩ := move_all p hp rat c (Set.finite_range c).toFinset
  refine ⟨q,hq,rq,eq,?_⟩
  intro a b e ba ea eb bad
  obtain ⟨v,u⟩ := gq a b e ba ea eb bad
  obtain ⟨ab,ae⟩ := u (by simp)
  exact good a b e ab ae ba ea eb v

variable {I : Type} {r : ℕ} [Fintype I] [DecidableEq I]

theorem global_realization (G : Grid r I) :
    ∃ q : Vertex r I → ℂ, Function.Injective q ∧ (∀ a, Gaussian (q a)) ∧
      (∀ a b e, b ≠ a → e ≠ a → e ≠ b → area (q a) (q b) (q e) ≠ 0) ∧
      ∀ a b, Adj G a b → UnitVec (q b - q a) := by
  classical
  obtain ⟨p,h⟩ := local_realization G
  let s := partition (layout G) (tags r)
  obtain ⟨q,hq,rq,eq,gq⟩ := translate p h.inj h.rational (Quotient.mk s)
    (fun a b e ab ae => h.good a b e (Quotient.exact ab) (Quotient.exact ae))
  refine ⟨q,hq,rq,gq,?_⟩
  intro a b hab
  rw [eq a b (Quotient.sound hab.same)]
  exact h.unit a b hab

end UnitDistance.Model.Spec
