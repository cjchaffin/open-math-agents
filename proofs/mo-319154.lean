import OMAStatements.S_mo_319154

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  set t : ℝ := B / (C * A + 1) with ht
  have hCA : 0 ≤ C * A := mul_nonneg hC hA.le
  have htpos : 0 < t := div_pos hB (by linarith)
  refine ⟨Real.sqrt t, Real.sqrt_pos.mpr htpos, ?_⟩
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
  have h4 : Real.sqrt t ^ 4 = t ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
  rw [h4, h2]
  have key : (C * A + 1) * t = B := by
    rw [ht]
    field_simp
  nlinarith
