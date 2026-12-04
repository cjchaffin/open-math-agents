import OMAStatements.S_mo_212259

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  refine ⟨fun x y hxy => ?_, by simp⟩
  have : x - y ≠ 0 := sub_ne_zero.mpr hxy
  field_simp
  ring
