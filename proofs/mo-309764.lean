import OMAStatements.S_mo_309764

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  intro v
  refine ⟨by norm_num [v], by norm_num [v], fun x hx => ?_, fun x y => ?_⟩
  · simp only [v]; rw [abs_of_nonpos (by linarith [hx.2])]; ring
  · simp only [v, Real.dist_eq]
    have := abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)
    rw [show 1 - |x - 1| - (1 - |y - 1|) = -(|x - 1| - |y - 1|) by ring, abs_neg]
    simpa using this
