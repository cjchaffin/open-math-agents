import OMAStatements.S_mo_121440

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_121440.main := by
  have h5 : Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) = 5 := by
    simp [Module.finrank_prod]
  have h6 : Module.finrank ℂ (TensorProduct ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) = 6 := by
    simp [Module.finrank_tensorProduct]
  refine ⟨h5, h6, fun ⟨e⟩ => ?_⟩
  have := e.finrank_eq
  omega
