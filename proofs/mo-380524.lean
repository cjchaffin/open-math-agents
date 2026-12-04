import OMAStatements.S_mo_380524

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hab h4
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact ha)
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hb)
  have key := orderOf_eq_prime_pow (p := 2) (n := 1) (x := a * b) ?_ (by norm_num; exact h4)
  · simpa using key
  · intro h2
    apply hab
    have h3 : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right (by rw [← sq]; simpa using h2)
    rw [mul_inv_rev, ha', hb'] at h3
    exact h3.symm
