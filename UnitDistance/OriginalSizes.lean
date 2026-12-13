import UnitDistance.Successive

/-! Restore the original parameter D and the ceiling of its square root. -/
noncomputable section
namespace UnitDistance.Full
open Real Construction Model Model.Spec Plane
open scoped Classical
variable {m : Counts}

theorem sq_pow (D : ℕ) (hd : 4 ≤ D) : D^2 ≤ 2^D := by
  induction D,hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem dimension_bounds (b : BalancedCounts m) (D : ℕ) (e : D = total m + 1) :
    2^(total m) ≤ dimension m * D ∧ dimension m ≤ 36*4^(total m)*D := by
  have hd : 0 < D := by omega
  have r : ceilRoot D ≤ D := by
    have hn := Nat.sqrt_le (D-1)
    unfold ceilRoot
    nlinarith [show D-1 < D by omega]
  have t : 0 < labels D := by unfold labels ceilRoot;omega
  have tp : labels D ≤ 4*D := by unfold labels;omega
  have p : P m ≤ dimension m := by
    rw [dimension,← e]
    exact Nat.le_mul_of_pos_right _ t
  obtain ⟨lo,hi⟩ := line_bounds b
  constructor
  · have l : lineNumber m ≤ layerSize m .first * D := by
      rw [← layer_line m .first]
      apply Nat.mul_le_mul_left
      rw [e]; simp only [total,letter]; omega
    exact lo.trans (l.trans (Nat.mul_le_mul_right _ (le_trans
      (Finset.single_le_sum (f:=layerSize m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) p)))
  · have q := (ratio_window b).1
    have v : P m ≤ 9 * 4^(total m) := by
      have u := Nat.le_mul_of_pos_right (P m) (Nat.succ_pos (total m))
      exact (u.trans q).trans (Nat.mul_le_mul_left _ hi)
    rw [dimension,← e]
    exact (Nat.mul_le_mul v tp).trans_eq (by ring)

theorem dimension_log (b : BalancedCounts m) (D : ℕ) (e : D = total m+1) (hd : 4 ≤ D) :
    log 2 / 4 * D ≤ log (dimension m:ℝ) ∧ log (dimension m:ℝ) ≤ 41 * D := by
  have dp : (4:ℝ) ≤ D := by exact_mod_cast hd
  have d0 : 0 < (D:ℝ) := by linarith
  have mp : 0 < (dimension m:ℝ) := by
    have h : 0 < labels (total m+1) := by unfold labels ceilRoot;omega
    exact_mod_cast Nat.mul_pos (P_pos m) h
  have dt : (D:ℝ) = (total m:ℝ)+1 := by exact_mod_cast e
  obtain ⟨lo,hi⟩ := dimension_bounds b D e
  have a := log_le_log (by positivity) (show (2:ℝ)^(total m) ≤ (dimension m:ℝ)*D by
    exact_mod_cast lo)
  have c := log_le_log mp (show (dimension m:ℝ) ≤ 36*4^(total m)*(D:ℝ) by exact_mod_cast hi)
  have q := log_le_log (by positivity) (show (D:ℝ)^2 ≤ 2^D by exact_mod_cast sq_pow D hd)
  rw [log_pow,log_mul mp.ne' d0.ne'] at a
  rw [log_mul (by positivity) d0.ne',log_mul (by norm_num) (by positivity),log_pow] at c
  rw [log_pow,log_pow] at q
  norm_num only [Nat.cast_ofNat] at q
  constructor
  · have pos : 0 < log 2 := log_pos (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right dp pos.le,congrArg (fun x => x*log 2) dt]
  · have k := mul_le_mul_of_nonneg_left (log_le_self (by norm_num : (0:ℝ) ≤ 4))
        (Nat.cast_nonneg (α:=ℝ) (total m))
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 36),log_le_self d0.le]

theorem full_sizes (D : ℕ) (hd : 4 ≤ D) :
    ∃ (m : Counts) (E : Finset (Coord (ceilRoot D))),
      BalancedCounts m ∧ D = total m + 1 ∧ E.card = D ∧
      (log 2 / 4 * D ≤ log (dimension m:ℝ) ∧ log (dimension m:ℝ) ≤ 41 * D) ∧
      |36*(lineNumber m:ℝ) / ((dimension m:ℝ)*√(D:ℝ)) - 1| ≤ 3/√(D:ℝ) ∧
      ∃ q : Vertex (ceilRoot D) (Sites E m) → Point, Placement q ∧
        (∀ a b, dist2 (q a) (q b) = 1 ↔ Adj (completeGrid E m) a b ∨ Adj (completeGrid E m) b a) ∧
        (Finset.univ.image q).card = 2^dimension m ∧ General (Finset.univ.image q) ∧
        edges (Finset.univ.image q) = lineNumber m * 2^(dimension m - 9) := by
  obtain ⟨m,b,t⟩ := balanced_exists (D-1)
  have e : D = total m+1 := by omega
  have room : D ≤ (Finset.univ : Finset (Coord (ceilRoot D))).card := by
    rw [Finset.card_univ,rectangle_card];exact root_room D
  obtain ⟨E,_,he⟩ := Finset.exists_subset_card_eq room
  refine ⟨m,E,b,e,he,dimension_log b D e hd,ratio_error b D e hd,?_⟩
  have h := exact_unit_graph E m (he.trans e)
  rw [he] at h
  subst D
  exact h

end UnitDistance.Full
