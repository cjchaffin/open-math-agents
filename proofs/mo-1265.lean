import OMAStatements.S_mo_1265
import Mathlib

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  have h1 : (4 * k + 3) ^ 2 = (2 * m) ^ 2 + 9 := by nlinarith
  have h2 : 2 * m < 4 * k + 3 := by nlinarith
  have h3 : 4 * k + 3 ≤ 2 * m + 1 := by nlinarith
  have h4 : m = 2 * k + 1 := by omega
  subst h4
  ring_nf at hm
  omega
