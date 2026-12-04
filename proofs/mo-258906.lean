import OMAStatements.S_mo_258906

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_258906.main := by
  intro G _ f hid x y
  simp [map_mul, hid]
