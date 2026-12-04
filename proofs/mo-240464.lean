import OMAStatements.S_mo_240464

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hc
  push Not at hc
  obtain ⟨hg, hh⟩ := hc
  have ha : a * (e * h - f * g) = 0 := by linear_combination e * hh - f * hg
  have hcc : c * (e * h - f * g) = 0 := by linear_combination g * hh - h * hg
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right h2
  have hc0 : c = 0 := (mul_eq_zero.mp hcc).resolve_right h2
  apply h1
  rw [ha0, hc0]
  ring
