import OMAStatements.S_mo_209075

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  intro m q
  refine ⟨fun t => ?_, by simp [m], fun t => ?_, ?_, ?_⟩
  · have h := (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add
      ((hasDerivAt_neg t).exp)).div_const 2
    refine h.congr_deriv ?_
    simp only [m]; ring
  · simp only [q, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · simp [q]; norm_num
  · have : (fun t => m t - q t) = fun t => Real.exp (-t) / 2 := by
      funext t; simp only [m, q]; ring
    rw [this]
    have := (Real.tendsto_exp_neg_atTop_nhds_zero).div_const 2
    simpa using this
