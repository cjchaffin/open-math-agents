import OMAStatements.S_mo_438524

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  have := Fact.mk hp
  exact IsCyclic.exists_generator
