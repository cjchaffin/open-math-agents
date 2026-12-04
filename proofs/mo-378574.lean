import OMAStatements.S_mo_378574

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_378574.main := by
  exact fun s hs _ => riemannZeta_ne_zero_of_one_le_re hs
