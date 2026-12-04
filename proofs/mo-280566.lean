import OMAStatements.S_mo_280566

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := by
  intro a ν hν h
  have ht : Nat.totient (2 ^ ν) = 2 ^ (ν - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  rw [← ht]
  exact Nat.ModEq.pow_totient h
