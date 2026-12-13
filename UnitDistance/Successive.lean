import UnitDistance.Ratio

noncomputable section
namespace UnitDistance.Full
open Construction

def Least (m : Counts) (i : Layer) := ∀ j, m (letter i) ≤ m j
variable {m : Counts} {i : Layer}

theorem has_layer (j : Letter) : ∃ k, letter k = j := by
  cases j
  · exact ⟨.first,rfl⟩
  · exact ⟨.second,rfl⟩
  · exact ⟨.third,rfl⟩

theorem has_least (m : Counts) : ∃ i, Least m i := by
  obtain ⟨j,_,h⟩ := Finset.exists_min_image Finset.univ m ⟨.zero,Finset.mem_univ _⟩
  obtain ⟨k,rfl⟩ := has_layer j
  exact ⟨k,fun l => h l (Finset.mem_univ _)⟩

theorem extra_balanced (b : BalancedCounts m) (l : Least m i) :
    BalancedCounts (extra m i) := by
  intro j k
  have hj := b j k
  have hl := l k
  unfold extra
  split
  · rename_i h
    rw [← h]
    omega
  · omega

theorem balanced_exists (n : ℕ) : ∃ m, BalancedCounts m ∧ total m = n := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ _ => Nat.zero_le _,rfl⟩
  | succ n ih =>
    obtain ⟨m,b,t⟩ := ih
    obtain ⟨k,l⟩ := has_least m
    exact ⟨extra m k,extra_balanced b l,by rw [total_extra,t]⟩

theorem predecessor (b : BalancedCounts m) (h : 0 < total m) :
    ∃ a i, BalancedCounts a ∧ Least a i ∧ m = extra a i := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ m ⟨.zero,Finset.mem_univ _⟩
  obtain ⟨k,rfl⟩ := has_layer j
  have mx (x) := hj x (Finset.mem_univ _)
  have pos : 0 < m (letter k) := by
    unfold total at h
    have := mx .zero
    have := mx .one
    have := mx .two
    omega
  let a : Counts := fun j => if letter k = j then m j - 1 else m j
  refine ⟨a,k,?_,?_,?_⟩
  · intro x y
    have := b x y
    have := mx x
    unfold a
    split <;> split <;> subst_vars <;> omega
  · intro x
    have := b (letter k) x
    simp only [a,if_pos rfl]
    split <;> subst_vars <;> omega
  · funext j
    simp only [extra,a]
    split
    · rename_i hk; rw [← hk]; omega
    · omega

theorem least_value (b : BalancedCounts m) (l : Least m i) :
    m (letter i) = total m / 3 := by
  have := l .zero
  have := l .one
  have := l .two
  have := b .zero (letter i)
  have := b .one (letter i)
  have := b .two (letter i)
  unfold total
  cases i <;> simp only [letter] at * <;> omega

theorem lineNumber_step (m : Counts) (i : Layer) :
    lineNumber (extra m i) * (m (letter i)+1) = (total m+2) * lineNumber m := by
  apply Nat.eq_of_mul_eq_mul_right (fact_pos m)
  rw [mul_assoc,← fact_extra,line_fact,total_extra,mul_assoc,line_fact,
    Nat.factorial_succ (total m+1)]

theorem growth (b : BalancedCounts m) (l : Least m i) :
    2 * lineNumber m ≤ lineNumber (extra m i) ∧ lineNumber (extra m i) ≤ 4 * lineNumber m := by
  have e := least_value b l
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (m (letter i)))
    rw [lineNumber_step,mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (m (letter i)))
    rw [lineNumber_step,mul_right_comm 4]
    exact Nat.mul_le_mul_right _ (by omega)

theorem line_bounds (b : BalancedCounts m) :
    2^(total m) ≤ lineNumber m ∧ lineNumber m ≤ 4^(total m) := by
  generalize e : total m = n
  induction n generalizing m with
  | zero =>
    have z : m = fun _ => 0 := by
      unfold total at e
      funext j
      cases j <;> omega
    subst m
    decide
  | succ n ih =>
    obtain ⟨a,i,ba,l,rfl⟩ := predecessor b (by omega)
    rw [total_extra] at e
    obtain ⟨lo,hi⟩ := ih ba (by omega)
    obtain ⟨x,y⟩ := growth ba l
    rw [pow_succ,pow_succ]
    omega

theorem label_step (D : ℕ) (hd : 2 ≤ D) : labels (D+1) ≤ 2*labels D := by
  have a : 1 ≤ Nat.sqrt (D-1) := Nat.le_sqrt.mpr (by omega)
  have b : Nat.sqrt D < ceilRoot D + 1 := Nat.sqrt_lt.mpr (by nlinarith [root_room D])
  unfold labels ceilRoot at *
  rw [Nat.add_sub_cancel]
  omega

theorem dimension_step (b : BalancedCounts m) (l : Least m i) (hd : 2 ≤ total m + 1) :
    dimension (extra m i) ≤ 8 * dimension m := by
  have hs (j) : layerSize (extra m i) j ≤ 4 * layerSize m j := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (m (letter j)))
    rw [mul_assoc,layer_line]
    apply le_trans _ (growth b l).2
    rw [← layer_line (extra m i) j]
    exact Nat.mul_le_mul_left _ (by unfold extra;omega)
  have p : P (extra m i) ≤ 4 * P m := by
    unfold P
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hs j
  rw [dimension,dimension,total_extra]
  exact (Nat.mul_le_mul p (label_step _ hd)).trans_eq (by ring)

end UnitDistance.Full
