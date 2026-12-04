import OMAStatements.S_mo_379382

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    have hb : b = -2 * a * r := by linear_combination h2
    subst hb
    have hc : c = a * r ^ 2 := by linear_combination h1
    subst hc
    ring
  · intro h
    refine ⟨-b / (2 * a), ?_, ?_⟩
    · field_simp
      linear_combination (-1 : ℂ) * h
    · field_simp
      ring
