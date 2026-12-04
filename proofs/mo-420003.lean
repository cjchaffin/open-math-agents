import OMAStatements.S_mo_420003

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  intro F
  have hlt : Module.finrank ℂ (Fin 2 → ℂ) < Module.finrank ℂ (Fin 3 → ℂ) := by simp
  have hk : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨v, hv0, hv⟩
