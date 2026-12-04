import OMAStatements.S_mo_247468

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ0 hμ1
  constructor
  · rw [div_mul_cancel₀ _ hs.ne', show 1 - μ - 1 = -μ by ring, abs_neg, abs_of_nonneg hμ0]
  · intro w hw
    rw [abs_le] at hw
    rw [abs_of_nonneg (div_nonneg (by linarith) hs.le)]
    have : (1 - μ) / s ≤ w := by
      rw [div_le_iff₀ hs]
      linarith
    exact this.trans (le_abs_self w)
