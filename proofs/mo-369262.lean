import OMAStatements.S_mo_369262

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  intro f x
  have hdf : ∀ y, deriv f y = 4 * y := by
    intro y
    have := (hasDerivAt_pow 2 y).const_mul (2:ℝ)
    rw [show f = fun x => 2 * x ^ 2 from rfl, this.deriv]; ring
  refine ⟨fun y => by simp only [f]; nlinarith [sq_nonneg y], by simp [x], fun n => ?_, fun C hC => ?_⟩
  · rw [hdf]; simp only [x]; ring
  · refine ⟨⌈C ^ 2⌉₊, ?_⟩
    set n := ⌈C ^ 2⌉₊
    have hn : C ^ 2 < (n : ℝ) + 1 := by
      have := Nat.le_ceil (C ^ 2); linarith
    have hs : C < Real.sqrt ((n : ℝ) + 1) := by
      rw [show C = Real.sqrt (C ^ 2) by rw [Real.sqrt_sq hC.le]]
      exact Real.sqrt_lt_sqrt (by positivity) hn
    have hx : |x n| = 3 ^ n := by simp [x, abs_pow]
    have h3 : (n : ℝ) + 1 ≤ 3 ^ n := by
      have : n + 1 ≤ 3 ^ n := Nat.lt_pow_self (by norm_num)
      exact_mod_cast this
    have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    rw [hx]
    have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
    nlinarith
