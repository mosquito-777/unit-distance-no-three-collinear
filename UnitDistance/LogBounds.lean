import UnitDistance.AllSizes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt

/-! Natural logarithms. The constants are deliberately loose. -/
noncomputable section
namespace UnitDistance.Construction
open Real

theorem block_gt_one (k : ℕ) : 1 < block k :=
  Nat.one_lt_two_pow (by have := (dim_ge k).1;omega)

theorem log_upper {k n : ℕ} (hn : 1 < n) (h : n < block (k+1)) :
    log (n:ℝ) ≤ 192 * (dim k:ℝ) := by
  have h2 : log 2 ≤ 1 := by
    linarith [ (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))]
  have he : (n:ℝ) ≤ (2:ℝ)^dim (k+1) := by exact_mod_cast (show n ≤ 2^dim (k+1) from h.le)
  calc
    _ ≤ log ((2:ℝ)^dim (k+1)) := log_le_log (Nat.cast_pos.mpr (by omega)) he
    _ = (dim (k+1):ℝ) * log 2 := log_pow _ _
    _ ≤ (dim (k+1):ℝ) := by
      simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (dim (k+1)))
    _ ≤ _ := by exact_mod_cast next_dim k

theorem dim_sites (k : ℕ) : dim k ≤ sites k * (4*radius k) :=
  Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem dim_upper (k : ℕ) :
    (dim k:ℝ) ≤ (3 * (3:ℝ)^(radius k * radius k)) * (4*(radius k:ℝ)) := by
  have h := (dim_sites k).trans (Nat.mul_le_mul_right (4*radius k) (sites_upper k))
  exact_mod_cast h

theorem loglog_upper {k n : ℕ} (hn : 1 < n) (h : n < block (k+1)) :
    √(log (log (n:ℝ))) ≤ 15 * (radius k:ℝ) := by
  have r2 : 2 ≤ (radius k:ℝ) := by exact_mod_cast radius_two k
  have hr : 0 < (radius k:ℝ) := by linarith
  have he := (log_upper hn h).trans (mul_le_mul_of_nonneg_left (dim_upper k) (by norm_num))
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  apply le_trans (log_le_log (log_pos (by exact_mod_cast hn)) he)
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,Nat.cast_mul]
  have e1 := log_le_self (by norm_num : (0:ℝ) ≤ 192)
  have e2 := log_le_self (by norm_num : (0:ℝ) ≤ 3)
  have e3 := log_le_self (show (0:ℝ) ≤ 4*radius k by positivity)
  have e4 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ (radius k:ℝ) * (radius k:ℝ) by positivity)
  nlinarith [sq_nonneg ((radius k:ℝ)-2)]

theorem dim_times_radius (k : ℕ) : dim k * radius k ≤ 48 * sites k * (k+1) := by
  calc
    _ ≤ sites k * (4*radius k) * radius k := Nat.mul_le_mul_right _ (dim_sites k)
    _ = 4 * sites k * (radius k * radius k) := by ring
    _ ≤ 4 * sites k * (12 * (k+1)) := Nat.mul_le_mul_left _ (square_bound k)
    _ = _ := by ring

theorem log_factor {k n : ℕ} (hn : 1 < n) (h : n < block (k+1)) :
    log (n:ℝ) * √(log (log (n:ℝ))) ≤ 138240 * (sites k:ℝ) * ((k:ℝ)+1) := by
  have he : (dim k:ℝ) * (radius k:ℝ) ≤ 48 * (sites k:ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast dim_times_radius k
  calc
    _ ≤ 192 * (dim k:ℝ) * (15 * (radius k:ℝ)) :=
      mul_le_mul (log_upper hn h) (loglog_upper hn h) (sqrt_nonneg _) (by positivity)
    _ = 2880 * ((dim k:ℝ) * (radius k:ℝ)) := by ring
    _ ≤ 2880 * (48 * (sites k:ℝ) * ((k:ℝ)+1)) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by ring

end UnitDistance.Construction
