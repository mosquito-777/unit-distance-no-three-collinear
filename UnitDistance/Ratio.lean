import UnitDistance.FullLines

/-! Uniform estimates for all balanced multiplicities in (1). -/
noncomputable section
namespace UnitDistance.Full
open Real Construction

def BalancedCounts (m : Counts) := ∀ i j, m i ≤ m j + 1
def ceilRoot (D : ℕ) := Nat.sqrt (D-1)+1
def labels (D : ℕ) := 4*ceilRoot D - 1
def dimension (m : Counts) := P m * labels (total m+1)

variable {m : Counts}

theorem layer_fact (m : Counts) (i : Layer) :
    layerSize m i * fact (extra m i) = (total m + 1).factorial := by
  have h := choose_three _ _ _ _ (total_extra m i)
  unfold layerSize
  change _ * fact (extra m i) = _ at h
  rw [← h,Nat.mul_div_cancel _ (fact_pos _)]

theorem line_fact (m : Counts) : lineNumber m * fact m = (total m+1).factorial := by
  have h := layer_fact m .first
  rw [fact_extra,← mul_assoc] at h
  rw [lineNumber,← h,Nat.mul_div_cancel _ (fact_pos _)]

theorem layer_line (m : Counts) (i : Layer) :
    layerSize m i * (m (letter i)+1) = lineNumber m := by
  apply Nat.eq_of_mul_eq_mul_right (fact_pos m)
  rw [Nat.mul_assoc,← fact_extra,layer_fact,line_fact]

theorem line_pos (m : Counts) : 0 < lineNumber m := by
  apply Nat.pos_of_mul_pos_right (b:=fact m)
  rw [line_fact]; exact Nat.factorial_pos _

theorem P_pos (m : Counts) : 0 < P m := by
  have h := line_pos m
  rw [← layer_line m .first] at h
  exact lt_of_lt_of_le (Nat.pos_of_mul_pos_right h)
    (Finset.single_le_sum (f:=layerSize m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

theorem window (h : BalancedCounts m) (j : Letter) :
    total m+1 ≤ 3*(m j+1) ∧ 3*(m j+1) ≤ total m+1+4 := by
  have h1 := h .zero j
  have h2 := h .one j
  have h3 := h .two j
  have h4 := h j .zero
  have h5 := h j .one
  have h6 := h j .two
  unfold total
  cases j <;> omega

theorem ratio_window (h : BalancedCounts m) :
    P m*(total m+1) ≤ 9*lineNumber m ∧ 9*lineNumber m ≤ P m*(total m+1+4) := by
  have eq : 9*lineNumber m = ∑ i, layerSize m i * (3 * (m (letter i) + 1)) := by
    simp only [show ∀ i, layerSize m i * (3 * (m (letter i)+1)) = 3*lineNumber m from
      fun i => by rw [mul_left_comm,layer_line],Finset.sum_const,Finset.card_univ,
      layer_card,smul_eq_mul]
    ring
  rw [eq,P,Finset.sum_mul,Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (window h _).1,
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (window h _).2⟩

theorem root_room (D : ℕ) : D ≤ ceilRoot D * ceilRoot D := by
  have h : D-1 < ceilRoot D * ceilRoot D := Nat.lt_succ_sqrt (D-1)
  unfold ceilRoot at *
  omega

theorem labels_window (D : ℕ) :
    4 * √(D:ℝ) - 1 ≤ labels D ∧ (labels D : ℝ) ≤ 4 * √(D:ℝ) + 3 := by
  have lo : √(D:ℝ) ≤ (ceilRoot D : ℝ) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [sq]
    exact_mod_cast root_room D
  have hi : (Nat.sqrt (D-1) : ℝ) ≤ √(D:ℝ) := by
    apply le_sqrt (by positivity) (by positivity) |>.mpr
    rw [sq]
    exact_mod_cast (Nat.sqrt_le (D-1)).trans (Nat.sub_le _ _)
  have e : (labels D : ℝ) = 4 * (ceilRoot D : ℝ) - 1 := by
    unfold labels
    rw [Nat.cast_sub (by unfold ceilRoot;omega)]
    push_cast
    rfl
  rw [e]
  constructor
  · linarith
  · unfold ceilRoot
    push_cast
    linarith

theorem ratio_error (h : BalancedCounts m) (D : ℕ) (size : D = total m+1) (hd : 4 ≤ D) :
    |36*(lineNumber m:ℝ) / ((dimension m:ℝ)*√(D:ℝ)) - 1| ≤ 3/√(D:ℝ) := by
  obtain ⟨l,u⟩ := ratio_window h
  rw [← size] at l u
  have l' : (P m:ℝ)*D ≤ 9*lineNumber m := by exact_mod_cast l
  have u' : 9*(lineNumber m:ℝ) ≤ P m*((D:ℝ)+4) := by exact_mod_cast u
  obtain ⟨a,b⟩ := labels_window D
  have hx : (2:ℝ) ≤ √(D:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num;exact_mod_cast hd)
  have xp : 0 < √(D:ℝ) := by linarith
  have tp : (0:ℝ) < labels D := by linarith
  have pp : (0:ℝ) < P m := by exact_mod_cast P_pos m
  have lo : (labels D:ℝ)*√(D:ℝ) - 4*D ≤ 3*labels D := by
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) D),mul_le_mul_of_nonneg_right b xp.le]
  have hi : 4*((D:ℝ)+4)-(labels D:ℝ)*√(D:ℝ) ≤ 3*labels D := by
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) D),mul_le_mul_of_nonneg_right a xp.le]
  rw [dimension,← size,Nat.cast_mul,div_sub_one (by positivity),abs_div,
    abs_of_pos (by positivity : 0 < (P m:ℝ)*labels D*√(D:ℝ)),div_le_iff₀ (by positivity)]
  rw [show 3/√(D:ℝ)*((P m:ℝ)*labels D*√(D:ℝ)) = 3*(P m:ℝ)*labels D by field_simp]
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left lo pp.le],
    by linarith [mul_le_mul_of_nonneg_left hi pp.le]⟩

theorem ratio_asymptotic (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ D : ℕ, N ≤ D →
    ∀ m : Counts, BalancedCounts m → D = total m+1 →
    |36*(lineNumber m:ℝ) / ((dimension m:ℝ)*√(D:ℝ)) - 1| < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((3/ε)^2)
  refine ⟨max 4 n,fun D hd m h size => (ratio_error h D size (le_trans (le_max_left _ _) hd)).trans_lt ?_⟩
  have h1 := hn.trans_le (show (n:ℝ) ≤ D by exact_mod_cast (le_max_right 4 n).trans hd)
  have h2 : 3/ε < √(D:ℝ) := by
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) D),sqrt_nonneg (D:ℝ)]
  rw [div_lt_iff₀ (lt_trans (by positivity) h2),mul_comm]
  exact (div_lt_iff₀ hε).mp h2

end UnitDistance.Full
