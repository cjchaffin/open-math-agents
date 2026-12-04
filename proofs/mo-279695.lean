import OMAStatements.S_mo_279695

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q h1 h2
  dsimp only
  field_simp
  ring
