import UnitDistance.Sizes

/-! Exact cardinality of the concrete site type. Positions of the first
two letters determine the rest of the word. -/
noncomputable section
namespace UnitDistance.Construction
open scoped Classical
variable {r : ℕ} {E : Finset (Coord r)} {k : ℕ}

def cnt (k : ℕ) (i : Layer) (j : Letter) := k + if letter i = j then 1 else 0

theorem cnt_sum (k : ℕ) (i : Layer) :
    cnt k i .zero + cnt k i .one + cnt k i .two = 3*k+1 := by
  cases i <;> simp [cnt,letter] <;> omega

def places (E : Finset (Coord r)) (w : Word r) (j : Letter) :=
  E.filter (fun e => w e = j)

theorem card_places (E : Finset (Coord r)) (w : Word r) (j : Letter) :
    (places E w j).card = (E.toList.map w).count j := by
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.Nodup.filter _ E.nodup_toList),
    List.toFinset_filter,Finset.toList_toFinset]
  simp [places]

abbrev Choices (E : Finset (Coord r)) (k : ℕ) (i : Layer) :=
  Σ x : ↥(E.powersetCard (cnt k i .zero)), ↥((E \ x.val).powersetCard (cnt k i .one))

def encode (p : Site E k) : Σ i, Choices E k i :=
  let x := places E p.val.2 .zero
  let y := places E p.val.2 .one
  have hx : x ∈ E.powersetCard (cnt k p.val.1 .zero) :=
    Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
      (card_places _ _ _).trans (p.property.2 _)⟩
  have hy : y ∈ (E \ x).powersetCard (cnt k p.val.1 .one) := by
    refine Finset.mem_powersetCard.mpr ⟨?_, (card_places _ _ _).trans (p.property.2 _)⟩
    intro a ha
    obtain ⟨m,e⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_sdiff.mpr ⟨m,by simp [x,places,e]⟩
  ⟨p.val.1,⟨x,hx⟩,⟨y,hy⟩⟩

theorem encode_inj : Function.Injective (encode (E:=E) (k:=k)) := by
  intro p q h
  have i : p.val.1 = q.val.1 := congrArg Sigma.fst h
  have x : places E p.val.2 .zero = places E q.val.2 .zero :=
    congrArg (fun z => z.2.1.val) h
  have y : places E p.val.2 .one = places E q.val.2 .one :=
    congrArg (fun z => z.2.2.val) h
  apply Subtype.ext; refine Prod.ext i ?_
  funext a
  by_cases m : a ∈ E
  · have h0 : p.val.2 a = .zero ↔ q.val.2 a = .zero := by
      simpa [places,m] using (show a ∈ places E p.val.2 .zero ↔ a ∈ places E q.val.2 .zero by rw [x])
    have h1 : p.val.2 a = .one ↔ q.val.2 a = .one := by
      simpa [places,m] using (show a ∈ places E p.val.2 .one ↔ a ∈ places E q.val.2 .one by rw [y])
    cases e : p.val.2 a <;> cases f : q.val.2 a <;> simp [e,f] at *
  · exact (p.property.1 a m).trans (q.property.1 a m).symm

theorem encode_surj (size : E.card = 3*k+1) : Function.Surjective (encode (E:=E) (k:=k)) := by
  rintro ⟨i,⟨x,hx⟩,⟨y,hy⟩⟩
  have ⟨sx,cx⟩ := Finset.mem_powersetCard.mp hx
  have ⟨sy,cy⟩ := Finset.mem_powersetCard.mp hy
  let w : Word r := fun a => if a ∈ E then
    (if a ∈ x then .zero else if a ∈ y then .one else .two) else .zero
  have aux (a) : a ∈ y → a ∈ E ∧ a ∉ x := fun h => Finset.mem_sdiff.mp (sy h)
  have px : places E w .zero = x := by
    ext a
    have := @sx a
    by_cases he : a ∈ E <;> by_cases hh : a ∈ x <;> by_cases hj : a ∈ y <;>
      simp [places,w,he,hh,hj] <;> tauto
  have py : places E w .one = y := by
    ext a
    have := aux a
    by_cases he : a ∈ E <;> by_cases hh : a ∈ x <;> by_cases hj : a ∈ y <;>
      simp [places,w,he,hh,hj] <;> tauto
  have pt : places E w .two = (E \ x) \ y := by
    ext a
    by_cases he : a ∈ E <;> by_cases hh : a ∈ x <;> by_cases hj : a ∈ y <;>
      simp [places,w,he,hh,hj]
  have hv : Valid E k (i,w) := by
    refine ⟨fun a h => by simp [w,h],?_⟩
    intro j
    change (E.toList.map w).count j = cnt k i j
    rw [← card_places]
    cases j
    · rw [px,cx]
    · rw [py,cy]
    · rw [pt,Finset.card_sdiff_of_subset sy,Finset.card_sdiff_of_subset sx,cx,cy,size]
      have := cnt_sum k i
      omega
  refine ⟨⟨(i,w),hv⟩,?_⟩
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  refine Sigma.ext ?_ ?_
  · exact Subtype.ext px
  apply (Subtype.heq_iff_coe_eq ?_).mpr
  · exact py
  · simp [encode,px]

def ways (k : ℕ) := (3*k+1).choose (k+1) * (2*k).choose k

theorem choice_card (size : E.card = 3*k+1) (i : Layer) :
    Fintype.card (Choices E k i) =
      (3*k+1).choose (cnt k i .zero) * (3*k+1 - cnt k i .zero).choose (cnt k i .one) := by
  unfold Choices
  rw [Fintype.card_sigma]
  have term (x : ↥(E.powersetCard (cnt k i .zero))) :
      Fintype.card ↥((E \ x.val).powersetCard (cnt k i .one)) =
      (3*k+1 - cnt k i .zero).choose (cnt k i .one) := by
    obtain ⟨s,c⟩ := Finset.mem_powersetCard.mp x.property
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_sdiff_of_subset s,c,size]
  simp only [term,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_coe,
    Finset.card_powersetCard,size]


open Nat

theorem choose_three (n a b c : ℕ) (h : a+b+c=n) :
    (n.choose a * (n-a).choose b) * (a.factorial * b.factorial * c.factorial) =
    n.factorial := by
  have e := Nat.choose_mul_factorial_mul_factorial (show b ≤ n-a by omega)
  rw [show n-a-b = c by omega] at e
  calc
    _ = n.choose a * a.factorial * ((n-a).choose b * b.factorial * c.factorial) := by ring
    _ = _ := by rw [e,Nat.choose_mul_factorial_mul_factorial (by omega)]

def denomCount (k : ℕ) := (k+1).factorial * k.factorial * k.factorial

theorem denom_pos (k : ℕ) : 0 < denomCount k :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

theorem ways_fact (k : ℕ) : ways k * denomCount k = (3*k+1).factorial := by
  have h := choose_three (3*k+1) (k+1) k k (by omega)
  rw [show 3*k+1-(k+1) = 2*k by omega] at h
  exact h

theorem ways_pos (k : ℕ) : 0 < ways k := by
  have h : 0 < ways k * denomCount k := by rw [ways_fact];exact Nat.factorial_pos _
  exact Nat.pos_of_mul_pos_right h

theorem choice_eq (size : E.card = 3*k+1) (i : Layer) :
    Fintype.card (Choices E k i) = ways k := by
  apply Nat.eq_of_mul_eq_mul_right (denom_pos k)
  rw [ways_fact, choice_card size]
  have e : denomCount k =
      (cnt k i .zero).factorial * (cnt k i .one).factorial * (cnt k i .two).factorial := by
    cases i <;> simp [denomCount,cnt,letter,mul_assoc,mul_comm]
  rw [e]
  exact choose_three _ _ _ _ (cnt_sum k i)

theorem site_card (size : E.card = 3*k+1) :
    Fintype.card (Site E k) = 3*ways k := by
  have e := Equiv.ofBijective encode ⟨encode_inj,encode_surj size⟩
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp [choice_eq size,layer_card]

theorem ways_step (k : ℕ) :
    ways (k+1) * ((k+2)*(k+1)*(k+1)) = ways k * ((3*k+4)*(3*k+3)*(3*k+2)) := by
  apply Nat.eq_of_mul_eq_mul_right (denom_pos k)
  have hd : (k+2)*(k+1)*(k+1) * denomCount k = denomCount (k+1) := by
    unfold denomCount
    rw [Nat.factorial_succ (k+1),Nat.factorial_succ k]; ring
  rw [Nat.mul_assoc,hd,ways_fact, mul_right_comm (ways k),ways_fact]
  rw [show 3*(k+1)+1 = 3*k+1+1+1+1 by omega, Nat.factorial_succ (3*k+1+1+1),
    Nat.factorial_succ (3*k+1+1),Nat.factorial_succ (3*k+1)]
  ring

theorem ways_upper_step (k : ℕ) : ways (k+1) ≤ 64 * ways k := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (show 3*k+4 ≤ 4*(k+2) by omega)
    (show 3*k+3 ≤ 4*(k+1) by omega)) (show 3*k+2 ≤ 4*(k+1) by omega)
  apply Nat.le_of_mul_le_mul_right (c := (k+2)*(k+1)*(k+1)) _ (by positivity)
  rw [ways_step]
  exact (Nat.mul_le_mul_left (ways k) h).trans_eq (by ring)

end UnitDistance.Construction
