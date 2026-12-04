import OMAStatements.S_mo_384758
import Mathlib

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  open OMA.S_mo_384758 in
  have key : ∀ (S : Set (Fin 2 → ℂ)) (v : ℂ → (Fin 2 → ℂ)), Continuous v →
      (∀ t, t ≠ 0 → v t ∈ S) → v 0 ∈ zcl S := by
    intro S v hv hS f hf
    have hc : Continuous fun t => MvPolynomial.eval (v t) f :=
      (MvPolynomial.continuous_eval f).comp hv
    have h1 : Filter.Tendsto (fun t => MvPolynomial.eval (v t) f) (nhdsWithin 0 {0}ᶜ)
        (nhds (MvPolynomial.eval (v 0) f)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : (fun t => MvPolynomial.eval (v t) f) =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ => 0 :=
      eventually_nhdsWithin_of_forall fun t ht => hf _ (hS t ht)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h0.symm)
  intro h
  have h0 : (0 : Fin 2 → ℂ) ∈ zcl (Z₁ \ Y) ∩ zcl (Z₂ \ Y) := by
    constructor
    · have := key (Z₁ \ Y) (fun t => ![0, t]) (by fun_prop) (fun t ht => by simp [Z₁, Y, ht])
      convert this using 1; ext i; fin_cases i <;> rfl
    · have := key (Z₂ \ Y) (fun t => ![t, t]) (by fun_prop) (fun t ht => by simp [Z₂, Y, ht])
      convert this using 1; ext i; fin_cases i <;> rfl
  rw [h] at h0
  have := h0 1 (fun s hs => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    simp only [Z₁, Z₂, Y, Set.mem_ofPred_eq] at h1 h2 h3
    exact absurd (h2 ▸ h1) h3)
  simp at this
