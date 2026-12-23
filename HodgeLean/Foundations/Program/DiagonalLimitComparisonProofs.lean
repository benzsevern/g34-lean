module

public import HodgeLean.Foundations.Program.LimitMixedHodge

@[expose] public section

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff UpperHalfPlane

namespace HodgeLean.Foundations.Program

theorem e1_limitHodge_eq_of_tendsto_aux (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (p : ℤ) (G : Submodule ℂ (V.L.cFiber (e1_cover z₀)))
    (hG : e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z p) UpperHalfPlane.atImInfty G) :
    e1_limitHodge V z₀ p = G := by
  have hex : ∃ A, e1_SubspaceTendsto
      (fun z ↦ e1_untwisted V z₀ z p) UpperHalfPlane.atImInfty A := ⟨G, hG⟩
  rw [e1_limitHodge, dite_eq_left hex]
  exact e1_subspaceTendsto_unique hex.choose_spec hG

theorem e1_monodromyLog_eq_sub_one_of_sq_zero_aux {K W : Type*}
    [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T : Module.End K W) (hT : (T - 1) ^ 2 = 0) :
    e1_monodromyLog T = T - 1 := by
  classical
  have hnil : IsNilpotent (T ^ (1 : ℕ) - 1) := ⟨2, by simpa only [pow_one] using hT⟩
  have hex : ∃ m : ℕ, 0 < m ∧ IsNilpotent (T ^ m - 1) := ⟨1, Nat.one_pos, hnil⟩
  have hfind : Nat.find hex = 1 :=
    (Nat.find_eq_iff hex).2 ⟨⟨Nat.one_pos, hnil⟩, fun n hn ⟨hn0, _⟩ ↦ by omega⟩
  rw [e1_monodromyLog, dite_eq_left hex, hfind]
  simp only [Nat.cast_one, inv_one, one_smul, pow_one]
  by_cases hd : 0 < Module.finrank K W
  · rw [e1_logUnipotent, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
    · simp only [pow_zero, Nat.cast_zero, zero_add, div_one, one_smul, pow_one]
    · intro j _ hj
      have hjpow : (T - 1) ^ (j + 1) = 0 := pow_eq_zero_of_le (by omega) hT
      rw [hjpow, smul_zero]
  · have hdim : Module.finrank K W = 0 := by omega
    haveI : Subsingleton W := (Module.finrank_eq_zero_iff_of_free K W).mp hdim
    exact Subsingleton.elim _ _

theorem e1_limitHodge_comap_inf_range_aux (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))}
    (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (i : W →ₗ[ℂ] V.L.cFiber (e1_cover z₀)) (hi : Function.Injective i)
    (M : Module.End ℂ W)
    (hM : (LinearMap.range M).map i ≤ LinearMap.range ((e1_N V z₀).baseChange ℂ)) :
    (e1_limitHodge V z₀ 1).comap i ⊓ LinearMap.range M = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hxF : i x ∈ e1_limitHodge V z₀ 1 := (Submodule.mem_inf.mp hx).1
  have hxM : i x ∈ LinearMap.range ((e1_N V z₀).baseChange ℂ) :=
    hM (Submodule.mem_map.mpr ⟨x, (Submodule.mem_inf.mp hx).2, rfl⟩)
  have hix : i x ∈ e1_limitHodge V z₀ 1 ⊓
      LinearMap.range ((e1_N V z₀).baseChange ℂ) := Submodule.mem_inf.mpr ⟨hxF, hxM⟩
  rw [e1_limitHodge_inf_range_weightOne V z₀ hw h0 hΛ] at hix
  rw [Submodule.mem_bot] at hix ⊢
  exact hi (hix.trans (map_zero i).symm)

#print axioms e1_limitHodge_eq_of_tendsto_aux
#print axioms e1_monodromyLog_eq_sub_one_of_sq_zero_aux
#print axioms e1_limitHodge_comap_inf_range_aux

end HodgeLean.Foundations.Program
