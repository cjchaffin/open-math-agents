import OMAStatements.S_mo_181767

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · unfold SimpleGraph.IsRegularOfDegree; decide +kernel
  · decide +kernel
  · unfold Pairwise; decide +kernel
