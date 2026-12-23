module
-- shake: keep-all

public import HodgeLean.Foundations.Program.LocalPeriodKernelMatricesDefs

public section

noncomputable section

namespace HodgeLean.Foundations.Program.LocalPeriodKernelMatrices

section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable (L : b2_LatticeLocalSystem B)

theorem local_kernel_matrices_of_period_functionals_aux
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (W : B → Set B)
    (hdim : ∀ b, 2 * Module.finrank ℂ (F b) = Module.finrank ℂ (L.cFiber b))
    (hfun : HasLocalHolomorphicPeriodFunctionals E L F W) :
    HasLocalKernelMatrices E L F W := by
  intro c
  obtain ⟨U, hU, hc, hUo, hW, m, φ, hhol, hker⟩ := hfun c
  let e := b2_coord (L.cFiber c)
  let v : Fin (Module.finrank ℂ (L.cFiber c)) → L.cFiber c := fun j ↦ e.symm (Pi.single j 1)
  refine ⟨U, hU, hc, hUo, hW, m, Module.finrank ℂ (L.cFiber c) - Module.finrank ℂ (F c),
    fun b i j ↦ φ i b (flatSection L U hU ⟨c, hc⟩ (v j) b), fun i j ↦ hhol i (v j), ?_⟩
  intro b hb
  let T := L.flatTransport U hU ⟨b, hb⟩ ⟨c, hc⟩
  let Ψ : (Fin (Module.finrank ℂ (L.cFiber c)) → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    LinearMap.pi fun i ↦ φ i b ∘ₗ T.symm.toLinearMap ∘ₗ e.symm.toLinearMap
  have hM : (Matrix.of fun i j ↦ φ i b (flatSection L U hU ⟨c, hc⟩ (v j) b)) =
      LinearMap.toMatrix' Ψ := by
    ext i j
    simp only [Matrix.of_apply, LinearMap.toMatrix'_apply, flatSection, dif_pos hb, Ψ,
      LinearMap.pi_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, v, T]
  have hlin : (Matrix.of fun i j ↦ φ i b (flatSection L U hU ⟨c, hc⟩ (v j) b)).mulVecLin = Ψ := by
    rw [hM, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hk : (LinearMap.ker Ψ).comap e.toLinearMap = (F b).map T.toLinearMap := by
    ext x
    rw [Submodule.mem_comap, LinearMap.mem_ker, Submodule.mem_map_equiv, ← hker b hb,
      Submodule.mem_iInf]
    simp only [LinearEquiv.coe_coe, Ψ, funext_iff, LinearMap.pi_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.symm_apply_apply, Pi.zero_apply, LinearMap.mem_ker]
  have hfrT : Module.finrank ℂ (L.cFiber b) = Module.finrank ℂ (L.cFiber c) :=
    T.finrank_eq
  have hkr : Module.finrank ℂ (LinearMap.ker Ψ) = Module.finrank ℂ (F b) := by
    calc Module.finrank ℂ (LinearMap.ker Ψ)
        = Module.finrank ℂ ((LinearMap.ker Ψ).map e.symm.toLinearMap) :=
          (LinearEquiv.finrank_map_eq e.symm _).symm
      _ = Module.finrank ℂ ((LinearMap.ker Ψ).comap e.toLinearMap) := by
          rw [Submodule.comap_equiv_eq_map_symm]
      _ = Module.finrank ℂ ((F b).map T.toLinearMap) := by rw [hk]
      _ = Module.finrank ℂ (F b) := LinearEquiv.finrank_map_eq T _
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_fin_fun] at hrn
  have hb2 := hdim b
  have hc2 := hdim c
  refine ⟨?_, ?_⟩
  · show Module.finrank ℂ (LinearMap.range
      (Matrix.of fun i j ↦ φ i b (flatSection L U hU ⟨c, hc⟩ (v j) b)).mulVecLin) = _
    rw [hlin]
    omega
  · show (LinearMap.ker
      (Matrix.of fun i j ↦ φ i b (flatSection L U hU ⟨c, hc⟩ (v j) b)).mulVecLin).comap _ = _
    rw [hlin]
    exact hk

end

end HodgeLean.Foundations.Program.LocalPeriodKernelMatrices
