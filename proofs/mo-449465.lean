import OMAStatements.S_mo_449465

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_449465.main := by
  open OMA.S_mo_449465 in
  intro d e
  have hu : IsUnit ((2:ℚ) • (1:Mat)) :=
    ⟨⟨(2:ℚ) • 1, (1/2:ℚ) • 1, by rw [smul_mul_smul_comm, one_mul]; norm_num,
      by rw [smul_mul_smul_comm, one_mul]; norm_num⟩, rfl⟩
  refine ⟨⟨1, (2:ℚ) • 1, isUnit_one, hu, by simp, ?_, ?_⟩, ?_⟩
  · simp
  · simp [d, e]
  · rintro ⟨a, b, h⟩
    have := congrFun (congrFun h 1) 0
    simp [d, e, OMA.S_mo_449465.gauge, mulT, Matrix.mul_apply, Fin.sum_univ_two] at this
