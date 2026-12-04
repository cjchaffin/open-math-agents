import OMAStatements.S_mo_201827

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, ← le_sub_iff_add_le, abs_le, abs_le, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    constructor
    · linarith
    · linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
