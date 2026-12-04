import OMAStatements.S_mo_239833

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have e : (a : ℝ) / q * (x + q) + b = ((a : ℝ) / q * x + b) + ((a : ℤ) : ℝ) := by
    field_simp
    ring
  rw [e, Int.fract_add_intCast]
