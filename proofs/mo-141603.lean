import OMAStatements.S_mo_141603

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_141603.main := by
  open OMA.S_mo_141603 in
  refine ⟨?_, ?_, ?_, one_ne_zero.symm⟩
  · unfold F; fun_prop
  · simp [F]
  · simp only [F]
    have : Complex.sin (2 * Real.pi * 1) = 0 := by
      rw [mul_one]; exact_mod_cast Complex.sin_two_pi
    rw [this]; ring
