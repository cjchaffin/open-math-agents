import OMAStatements.S_mo_481875
import Mathlib

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  have hs : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 29 := Real.sqrt_nonneg _
  have hu0 : 0 ≤ (5 + Real.sqrt 29) / 2 := by positivity
  have ht2 : Real.sqrt ((5 + Real.sqrt 29) / 2) ^ 2 = (5 + Real.sqrt 29) / 2 := Real.sq_sqrt hu0
  have h12 : Real.sqrt ((5 + Real.sqrt 29) / 2) ^ (12:ℤ) = ((5 + Real.sqrt 29) / 2) ^ 6 := by
    rw [show (12:ℤ) = ((2 * 6 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul, ht2]
  have huv : ((5 + Real.sqrt 29) / 2) * ((Real.sqrt 29 - 5) / 2) = 1 := by nlinarith
  have hm12 : Real.sqrt ((5 + Real.sqrt 29) / 2) ^ (-12:ℤ) = ((Real.sqrt 29 - 5) / 2) ^ 6 := by
    rw [zpow_neg, h12]
    exact inv_eq_of_mul_eq_one_right (by rw [← mul_pow, huv, one_pow])
  rw [h12, hm12]
  linear_combination (13559171899/16 + 457455281/16 * Real.sqrt 29 ^ 2 + 6169757/8 * Real.sqrt 29 ^ 4 + 90983/8 * Real.sqrt 29 ^ 6 + 779/16 * Real.sqrt 29 ^ 8 + 1/16 * Real.sqrt 29 ^ 10) * hs
