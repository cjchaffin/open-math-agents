import OMAStatements.S_mo_408565

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have hV : ∀ r, OMA.S_mo_408565.V r = max (min r 1) 0 := by
    intro r
    have hs : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo (0:ℝ) (min r 1) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, lt_min_iff]
      tauto
    rw [OMA.S_mo_408565.V, hs, Real.volume_Ioo, ENNReal.toReal_ofReal', sub_zero]
  refine ⟨hV, fun hd => not_differentiableAt_abs_zero ?_⟩
  have he : (fun r : ℝ => 2 * OMA.S_mo_408565.V r - r) =ᶠ[nhds 0] (abs : ℝ → ℝ) := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [hV, min_eq_left (le_of_lt hr)]
    rcases le_total r 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
  exact ((hd.const_mul 2).sub differentiableAt_id).congr_of_eventuallyEq he.symm
