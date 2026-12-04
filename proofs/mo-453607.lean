import OMAStatements.S_mo_453607

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  have h : (OMA.S_mo_453607.rays i).det = -1 := by
    simp [OMA.S_mo_453607.rays, Matrix.det_fin_two]
  refine ⟨h, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, h]
  exact isUnit_one.neg
