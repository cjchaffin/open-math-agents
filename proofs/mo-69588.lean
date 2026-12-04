import OMAStatements.S_mo_69588

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    by_contra hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have : Real.arctan x < 0 := Real.arctan_lt_zero.mpr hx
      nlinarith
    · have : 0 < Real.arctan x := Real.arctan_pos.mpr hx
      nlinarith
  · rintro rfl
    simp
