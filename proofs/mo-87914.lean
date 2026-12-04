import OMAStatements.S_mo_87914

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  have h1 : f - g ^ 2 = h ^ 2 := by rw [hf]; ring
  refine ⟨by rw [hf]; positivity, by rw [hf]; nlinarith [sq_nonneg h], ?_⟩
  rw [h1, Real.sqrt_sq_eq_abs]
  rcases abs_choice h with e | e
  · left; rw [e]
  · right; rw [e]; ring
