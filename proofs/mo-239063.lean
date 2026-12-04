import OMAStatements.S_mo_239063

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_239063.main := by
  intro p A _ _ D x
  rw [Derivation.leibniz_pow]
  rw [← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero A p, zero_smul]
