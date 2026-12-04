import OMAStatements.S_mo_279520

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  open Polynomial OMA.S_mo_279520 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P₁, P₂]; ring
  · simp [P₂, P₃]; ring
  · simp [P₃, P₄]; ring
  · intro h
    have := congrArg (fun p => Polynomial.eval 0 p) h
    simp [P₁, P₂] at this
