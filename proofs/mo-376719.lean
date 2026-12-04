import OMAStatements.S_mo_376719

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  open OMA.S_mo_376719 in
  have hEF : bracket E F = H := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bracket, E, F, H]
  refine ⟨hEF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [eta, E]
  · simp [eta, F]
  · simp [eta, H]
  · rw [hEF]; simp [eta, H]
  · simp [eta, bracket, H, E]
  · simp [eta, bracket, H, F]
