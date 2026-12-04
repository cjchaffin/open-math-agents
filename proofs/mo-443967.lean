import OMAStatements.S_mo_443967

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_443967.main := by
  intro G A _ _ χ g hg
  exact Abelianization.commutator_subset_ker χ hg
