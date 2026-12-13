import UnitDistance.Statement

/-!
An additional route through the actual rational mask span.  The strong
conclusion about non-edges is kept separate from the interpolation step.
No theorem of the original project is replaced.
-/
noncomputable section
namespace UnitDistance.Paper
open Model Model.Spec SpanModel Plane Enumeration Construction Filter
open scoped ComplexConjugate Classical

section
variable {I : Type} {r : ℕ} [Fintype I] [DecidableEq I] {G : Grid r I}

def cosets (G : Grid r I) : Setoid (Vertex r I) where
  r := InCoset G
  iseqv := by
    constructor
    · intro a
      unfold InCoset
      rw [sub_self]
      exact (H G).zero_mem
    · intro a b h
      unfold InCoset at *
      simpa only [neg_sub] using (H G).neg_mem h
    · intro a b c h k
      unfold InCoset at *
      have e := (H G).add_mem k h
      rwa [sub_add_sub_cancel] at e

theorem avoids_coset {p : Vertex r I → CC} {d : CC} (h : Draw G p d)
    (a b c : Vertex r I) (ab : InCoset G a b) (ac : InCoset G a c)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    ∀ᶠ u in generic, det (p b u / d u - p a u / d u) (p c u / d u - p a u / d u) ≠ 0 := by
  have f := h.diff a b
  have g := h.diff a c
  have l := (f.main.mul g.rev).sub (g.main.mul f.rev)
  filter_upwards [l.zero_iff,h.denom] with u h0 hd
  rw [div_sub_div_same,div_sub_div_same,det_div]
  apply div_ne_zero _ (mul_ne_zero hd (by simpa using hd))
  intro bad
  obtain ⟨s,t,hn⟩ := Cases.paper_exclusion ab ac ba ca cb
  rw [bit_difference,bit_difference] at hn
  exact hn ((h0.mp bad) s t)

/-- Shift exactly the classes of H. Any unit edge left after shifting
    lies in one class and has a symbolic unit identity there. -/
theorem realize (G : Grid r I) :
    ∃ q : Vertex r I → ℂ, Function.Injective q ∧ (∀ a, Gaussian (q a)) ∧
      (∀ a b c, b ≠ a → c ≠ a → c ≠ b → area (q a) (q b) (q c) ≠ 0) ∧
      (∀ a b, Adj G a b → UnitVec (q b - q a)) ∧
      (∀ a b, UnitVec (q b - q a) → InCoset G a b ∧ UnitIdentity G a b) := by
  choose p hp using (fun a => edge_ready G (fun _ _ => false) a)
  obtain ⟨d,hd⟩ := normal_ready G
  have dra : Draw G p d := ⟨hp,hd⟩
  let P := fun u a => p a u / d u
  have inj : ∀ᶠ u in generic, ∀ a b, b ≠ a → P u b ≠ P u a := by
    simp only [eventually_all]
    exact dra.separates
  have good : ∀ᶠ u in generic, ∀ a b c, InCoset G a b → InCoset G a c →
      b ≠ a → c ≠ a → c ≠ b → det (P u b - P u a) (P u c - P u a) ≠ 0 := by
    simp only [eventually_all]
    exact avoids_coset dra
  have unit : ∀ᶠ u in generic, ∀ a b, Adj G a b → UnitVec (P u b - P u a) := by
    simp only [eventually_all]
    exact dra.length
  have rev : ∀ᶠ u in generic, ∀ a b, UnitVec (P u b - P u a) → UnitIdentity G a b := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    exact dra.recognizes a
  obtain ⟨u,hi,hg,he,hr⟩ := (inj.and (good.and (unit.and rev))).exists
  have ip : Function.Injective (P u) := fun a b e => by_contra fun hn => hi b a hn e
  have rat : ∀ a, Gaussian (P u a) := fun a => ((hp a).rat u).div (hd.rat u)
  let cl := Quotient.mk (cosets G)
  letI : Finite (Quotient (cosets G)) := Finite.of_surjective cl Quotient.mk_surjective
  obtain ⟨q,hq,rq,eq,gq⟩ := translate (P u) ip rat cl
    (fun a b c ab ac => hg a b c (Quotient.exact ab) (Quotient.exact ac))
  obtain ⟨w,hw,rw',gw,ew,uw⟩ := clear_cross q cl hq rq gq
  have e (a b) (h : cl a = cl b) : w b-w a = P u b-P u a := (ew a b h).trans (eq a b h)
  refine ⟨w,hw,rw',gw,?_,?_⟩
  · intro a b hab
    rw [e a b (Quotient.sound (Adj_coset hab))]
    exact he a b hab
  · intro a b h
    have h' := uw a b h
    rw [e a b h'] at h
    exact ⟨Quotient.exact h',hr a b h⟩

theorem prescribed (G : Grid r I) :
    ∃ q : Vertex r I → Point, Placement q ∧ ∀ a b, Adj G a b → dist2 (q a) (q b) = 1 := by
  obtain ⟨p,hp,rp,g,f,_⟩ := realize G
  obtain ⟨q,hq,h⟩ := as_pairs hp rp g
  exact ⟨q,hq,fun a b t => h a b (f a b t)⟩

theorem precise (prof : Profile G) :
    ∃ q : Vertex r I → Point, Placement q ∧
      ∀ a b, dist2 (q a) (q b) = 1 ↔ Adj G a b ∨ Adj G b a := by
  obtain ⟨p,hp,rp,g,f,bk⟩ := realize G
  have u (a b) : UnitVec (p b-p a) ↔ Adj G a b ∨ Adj G b a := by
    constructor
    · intro h
      obtain ⟨same,hid⟩ := bk a b h
      exact hid.adj prof (same_of_coset same)
    · rintro (ab|ba)
      · exact f a b ab
      · rw [← neg_sub (p a) (p b)]
        simpa only [UnitVec,map_neg,neg_mul_neg] using f b a ba
  choose x y he using rp
  let q : Vertex r I → Point := fun a => (x a,y a)
  have e (a) : embed (q a) = p a := (he a).symm
  refine ⟨q,⟨fun a b h => hp (by rw [← e a,← e b,h]),
    fun a b c ba ca cb => embed_area _ _ _ (by simp only [e]; exact g a b c ba ca cb)⟩,?_⟩
  intro a b
  rw [← u,← e a,← e b]
  exact ⟨unit_embed _ _,embed_unit _ _⟩

theorem count_precise (prof : Profile G) :
    ∃ q : Vertex r I → Point, Placement q ∧
      (∀ a b, dist2 (q a) (q b) = 1 ↔ Adj G a b ∨ Adj G b a) ∧
      (Finset.univ.image q).card = 2^(M r I) ∧ General (Finset.univ.image q) ∧
      edges (Finset.univ.image q) = Fintype.card (Line G) * 2^(M r I - 9) := by
  obtain ⟨q,hq,hu⟩ := precise prof
  let L := (id : Line G → Line G)
  obtain ⟨h,g,b⟩ := count_exact_image hq _ (pair_inj L Function.injective_id)
    (fun a b => (hu a b).trans (all_pairs a b))
  rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_div_cancel _ (by decide),sample_count] at b
  exact ⟨q,hq,hu,h.trans vertex_count,g,b⟩

variable {J : Type} [Fintype J]

theorem count_prescribed (L : J → Line G) (hL : Function.Injective L) :
    ∃ s : Finset Point, s.card = 2^(M r I) ∧ General s ∧
      Fintype.card J * 2^(M r I-9) ≤ edges s := by
  obtain ⟨q,hq,hu⟩ := prescribed G
  have h (s : Samples L × Bool) : dist2 (q (pair L s).1) (q (pair L s).2) = 1 := by
    rcases s with ⟨⟨i,f⟩,v⟩
    have e := hu _ _ ⟨L i,endpoint_mask _ f⟩
    cases v
    · exact e
    · change dist2 (q (endpoint (L i) f true)) (q (endpoint (L i) f false)) = 1
      rw [← e]
      unfold dist2
      ring
  obtain ⟨s,hs,g,b⟩ := count_image hq _ (pair_inj L hL) h
  rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_div_cancel _ (by decide),sample_count] at b
  exact ⟨s,hs.trans vertex_count,g,b⟩

end

section
open Full Real
variable {r : ℕ}

theorem exact_graph (E : Finset (Coord r)) (m : Counts) (size : E.card = Full.total m+1) :
    ∃ q : Vertex r (Sites E m) → Point, Placement q ∧
      (∀ a b, dist2 (q a) (q b) = 1 ↔ Adj (completeGrid E m) a b ∨ Adj (completeGrid E m) b a) ∧
      (Finset.univ.image q).card = 2^(P m * (4*r-1)) ∧ General (Finset.univ.image q) ∧
      edges (Finset.univ.image q) = (E.card.factorial / fact m) * 2^(P m * (4*r-1)-9) := by
  have h := count_precise (complete_profile E m)
  rw [dimension_formula size,line_count size,lineNumber,← size] at h
  exact h

theorem complete_blocks (D : ℕ) (hd : 4 ≤ D) :
    ∃ (m : Counts) (E : Finset (Coord (ceilRoot D))),
      BalancedCounts m ∧ D = Full.total m + 1 ∧ E.card = D ∧
      (log 2 / 4 * D ≤ log (dimension m:ℝ) ∧ log (dimension m:ℝ) ≤ 41 * D) ∧
      |36*(lineNumber m:ℝ) / ((dimension m:ℝ)*√(D:ℝ)) - 1| ≤ 3/√(D:ℝ) ∧
      ∃ q : Vertex (ceilRoot D) (Sites E m) → Point, Placement q ∧
        (∀ a b, dist2 (q a) (q b) = 1 ↔ Adj (completeGrid E m) a b ∨ Adj (completeGrid E m) b a) ∧
        (Finset.univ.image q).card = 2^dimension m ∧ General (Finset.univ.image q) ∧
        edges (Finset.univ.image q) = lineNumber m * 2^(dimension m - 9) := by
  obtain ⟨m,b,t⟩ := balanced_exists (D-1)
  have e : D = Full.total m+1 := by omega
  have room : D ≤ (Finset.univ : Finset (Coord (ceilRoot D))).card := by
    rw [Finset.card_univ,rectangle_card];exact root_room D
  obtain ⟨E,_,he⟩ := Finset.exists_subset_card_eq room
  refine ⟨m,E,b,e,he,dimension_log b D e hd,ratio_error b D e hd,?_⟩
  have h := exact_graph E m (he.trans e)
  rw [he] at h
  subst D
  exact h

end

section
variable {r : ℕ} (E : Finset (Coord r)) (k : ℕ)

theorem composition :
    ∃ s : Finset Point, s.card = 2^(M r (Site E k)) ∧ General s ∧
      Fintype.card (Site E k)*(k+1)*2^(M r (Site E k)-9) ≤ 3 * edges s := by
  obtain ⟨s,hs,hg,he⟩ := count_prescribed (fun l : ↥(family E k) => l.val) Subtype.val_injective
  rw [Fintype.card_coe] at he
  refine ⟨s,hs,hg,?_⟩
  calc
    _ ≤ ((family E k).card*3)*2^(M r (Site E k)-9) := Nat.mul_le_mul_right _ (incidence E k)
    _ = 3*((family E k).card*2^(M r (Site E k)-9)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

end

theorem sized_block (k : ℕ) :
    ∃ s : Finset Point, s.card = block k ∧ General s ∧
      sites k * (k+1) * block k ≤ 1536 * edges s := by
  obtain ⟨E,h⟩ := pick_coords k
  obtain ⟨s,hs,g,he⟩ := composition E k
  have e : Fintype.card (Site E k) = sites k := site_card h
  have m : M (radius k) (Site E k) = dim k := by rw [M,e];rfl
  rw [m] at hs
  rw [m,e] at he
  refine ⟨s,hs,g,?_⟩
  have hb : block k = 2^(dim k-9) * 512 := by
    change 2^(dim k) = 2^(dim k-9) * 2^9
    rw [← pow_add,Nat.sub_add_cancel (dim_ge k).1]
  rw [hb,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right 512 he).trans_eq (by ring)

theorem interpolate (n : ℕ) (hn : block 0 ≤ n) :
    ∃ (k : ℕ) (u : Finset Point), block k ≤ n ∧ n < block (k+1) ∧ u.card = n ∧
      General u ∧ n * sites k * (k+1) ≤ 3072 * edges u := by
  obtain ⟨k,hb,hnext⟩ := locate n hn
  obtain ⟨s,hs,g,h⟩ := sized_block k
  obtain ⟨u,hu,gu,huge⟩ := Plane.copies s g (n / block k) (n % block k)
  rw [hs, Nat.mul_comm, Nat.div_add_mod] at hu
  have pos : 0 < block k := Nat.pow_pos (by decide)
  refine ⟨k,u,hb,hnext,hu,gu,?_⟩
  calc
    _ ≤ 2 * (n / block k) * block k * sites k * (k+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (cover pos hb))
    _ = 2 * (n / block k) * (sites k * (k+1) * block k) := by ring
    _ ≤ 2 * (n / block k) * (1536 * edges s) := Nat.mul_le_mul_left _ h
    _ = 3072 * (n / block k * edges s) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ huge

open Real

theorem finite (n : ℕ) (hn : 2097152 ≤ n) :
    ∃ s : Finset (ℚ × ℚ), s.card = n ∧ Plane.General s ∧
      (1 / 424673280 : ℝ) * (n:ℝ) * log (n:ℝ) * √(log (log (n:ℝ))) ≤
        (Plane.edges s : ℝ) := by
  obtain ⟨k,u,_,hnext,hu,g,h⟩ := interpolate n (by rw [threshold];exact hn)
  refine ⟨u,hu,g,?_⟩
  have he : (n:ℝ) * (sites k:ℝ) * ((k:ℝ)+1) ≤ 3072 * (edges u:ℝ) := by exact_mod_cast h
  have hl := log_factor (show 1 < n by omega) hnext
  calc
    _ = ((n:ℝ)/424673280) * (log (n:ℝ)*√(log (log (n:ℝ)))) := by ring
    _ ≤ ((n:ℝ)/424673280) * (138240 * (sites k:ℝ) * ((k:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = ((n:ℝ) * (sites k:ℝ) * ((k:ℝ)+1)) / 3072 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num : (0:ℝ) < 3072)).mpr (by rwa [mul_comm _ (3072:ℝ)])

theorem unfolded (n : ℕ) (hn : 2097152 ≤ n) :
    ∃ s : Finset (ℚ × ℚ), s.card = n ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, b ≠ a → c ≠ a → c ≠ b →
        (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0) ∧
      ∃ idx : ↥s ≃ Fin n,
        (1 / 424673280 : ℝ) * (n:ℝ) * log (n:ℝ) * √(log (log (n:ℝ))) ≤
          (Fintype.card {e : ↥s × ↥s //
            (e.2.val.1-e.1.val.1)^2 + (e.2.val.2-e.1.val.2)^2 = 1 ∧ idx e.1 < idx e.2} : ℝ) := by
  obtain ⟨s,hs,hg,h⟩ := finite n hn
  obtain ⟨idx,he⟩ := numbered_edges s hs
  exact ⟨s,hs,hg,idx,by rw [← he]; exact h⟩

/-- The ratio exceeds every fixed real number for all sufficiently large n.
    This is the rational version of the limsup question, with a full limit. -/
theorem ratio_diverges (B : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B < (uQ n : ℝ) / ((n:ℝ) * log (n:ℝ)) := by
  let A := 424673280 * (B+1)
  obtain ⟨j,hj⟩ := exists_nat_gt (exp (exp (A^2)))
  refine ⟨max 2097152 j, ?_⟩
  intro n hn
  have hn0 := (le_max_left 2097152 j).trans hn
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn2 : exp (exp (A^2)) ≤ (n:ℝ) :=
    hj.le.trans (by exact_mod_cast (le_max_right 2097152 j).trans hn)
  have h1 := log_le_log (exp_pos _) hn2
  rw [log_exp] at h1
  have h2 := log_le_log (exp_pos _) h1
  rw [log_exp] at h2
  have h3 : A ≤ √(log (log (n:ℝ))) := Real.le_sqrt_of_sq_le h2
  have h4 : B < (1/424673280 : ℝ) * √(log (log (n:ℝ))) := by
    dsimp [A] at h3
    linarith
  obtain ⟨s,hs,hg,h⟩ := finite n hn0
  have hm : edges s ≤ uQ n := le_csSup (Plane.bounded n) ⟨s,hs,hg,rfl⟩
  have hp := mul_pos (lt_trans zero_lt_one hn1) (log_pos hn1)
  apply (lt_div_iff₀ hp).mpr
  calc
    _ < (1/424673280 : ℝ) * √(log (log (n:ℝ))) * ((n:ℝ) * log (n:ℝ)) :=
      mul_lt_mul_of_pos_right h4 hp
    _ = (1/424673280 : ℝ) * (n:ℝ) * log (n:ℝ) * √(log (log (n:ℝ))) := by ring
    _ ≤ (edges s:ℝ) := h
    _ ≤ (uQ n:ℝ) := by exact_mod_cast hm

end UnitDistance.Paper
