import OMAStatements.S_mo_217402

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn h
  exact (hq.mul_left hn).isUnit_of_dvd' ⟨m, by rw [h]; ring⟩ dvd_rfl
