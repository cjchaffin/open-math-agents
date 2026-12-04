import OMAStatements.S_mo_401631

-- Credit: @cjchaffin

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hv : ∀ x, 0 < Real.sin x → v x = 1/2 := by
    intro x hx; simp only [v, if_pos hx]; norm_num
  have hev : v =ᶠ[𝓝[>] (0:ℝ)] fun _ => 1/2 := by
    have : Ioo (0:ℝ) Real.pi ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT Real.pi_pos
    filter_upwards [this] with x hx
    exact hv x (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have hv0 : v 0 = 1 := by simp [v]
  have hlim : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := tendsto_const_nhds.congr' hev.symm
  refine ⟨Real.lipschitzWith_sin, fun x => Real.abs_sin_le_one x, hv0, hlim, fun hc => ?_⟩
  have h2 : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (v 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [hv0] at h2
  have := tendsto_nhds_unique h2 hlim
  norm_num at this
