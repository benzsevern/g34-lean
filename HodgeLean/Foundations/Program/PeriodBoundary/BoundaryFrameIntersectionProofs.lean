module

public import HodgeLean.Foundations.Program.VariationHodgeDefs
public import HodgeLean.Foundations.Program.PrymVariationFramesKernel

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program

namespace BoundaryFrameIntersection

/-- A linear map onto coordinates of the quotient by `E`; its kernel is `E`. Source: Axler, Linear
Algebra Done Right, 4th ed. (2024), §3E (quotient spaces), citation not checked against the text. -/
def quotientCoords {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (E : Submodule ℂ M) : M →ₗ[ℂ] (Fin (Module.finrank ℂ (M ⧸ E)) → ℂ) :=
  (Module.finBasis ℂ (M ⧸ E)).equivFun.toLinearMap ∘ₗ E.mkQ

theorem ker_quotientCoords {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (E : Submodule ℂ M) : LinearMap.ker (quotientCoords E) = E := by
  unfold quotientCoords
  rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]

example (E : Submodule ℂ (Fin 2 → ℂ)) : LinearMap.ker (quotientCoords E) = E :=
  ker_quotientCoords E

/-- The matrix of the quotient coordinates of a frame. Source: Axler, Linear Algebra Done Right, 4th ed.
(2024), §3C (matrices of linear maps), citation not checked against the text. -/
def frameQuotientMatrix {k m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (σ : Fin m → (Fin k → ℂ) → M) (E : Submodule ℂ M) (u : Fin k → ℂ) :
    Matrix (Fin (Module.finrank ℂ (M ⧸ E))) (Fin m) ℂ :=
  Matrix.of fun a i ↦ quotientCoords E (σ i u) a

example (σ : Fin 2 → (Fin 1 → ℂ) → (Fin 3 → ℂ)) (E : Submodule ℂ (Fin 3 → ℂ))
    (u : Fin 1 → ℂ) (a : Fin (Module.finrank ℂ ((Fin 3 → ℂ) ⧸ E))) (i : Fin 2) :
    frameQuotientMatrix σ E u a i = quotientCoords E (σ i u) a :=
  rfl

theorem frameQuotientMatrix_mulVecLin {k m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module.Finite ℂ M] (σ : Fin m → (Fin k → ℂ) → M) (E : Submodule ℂ M) (u : Fin k → ℂ) :
    (frameQuotientMatrix σ E u).mulVecLin =
      quotientCoords E ∘ₗ Fintype.linearCombination ℂ (fun i ↦ σ i u) := by
  apply LinearMap.ext
  intro x
  funext a
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, frameQuotientMatrix,
    Matrix.of_apply, LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end BoundaryFrameIntersection

theorem boundary_frame_inf_analytic_aux {k m r : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (W : Set (Fin k → ℂ)) (hW : IsOpen W)
    (σ : Fin m → (Fin k → ℂ) → M)
    (hσ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord M (σ i u)) W)
    (hli : ∀ u ∈ W, LinearIndependent ℂ (fun i ↦ σ i u))
    (E : Submodule ℂ M)
    (hr : ∀ u ∈ W, Module.finrank ℂ
      ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ E) = r)
    (u₀ : Fin k → ℂ) (hu₀ : u₀ ∈ W) :
    ∃ W' : Set (Fin k → ℂ), IsOpen W' ∧ u₀ ∈ W' ∧ W' ⊆ W ∧
      ∃ τ : Fin r → (Fin k → ℂ) → M,
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord M (τ i u)) W') ∧
        ∀ u ∈ W', LinearIndependent ℂ (fun i ↦ τ i u) ∧
          Submodule.span ℂ (Set.range fun i ↦ τ i u) =
            Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ E := by
  classical
  let q := BoundaryFrameIntersection.quotientCoords E
  let S : (Fin k → ℂ) → (Fin m → ℂ) →ₗ[ℂ] M := fun u ↦
    Fintype.linearCombination ℂ (fun i ↦ σ i u)
  let N := BoundaryFrameIntersection.frameQuotientMatrix σ E
  have hNS (u : Fin k → ℂ) : (N u).mulVecLin = q ∘ₗ S u :=
    BoundaryFrameIntersection.frameQuotientMatrix_mulVecLin σ E u
  have hq : LinearMap.ker q = E := BoundaryFrameIntersection.ker_quotientCoords E
  have hker (u : Fin k → ℂ) : LinearMap.ker (N u).mulVecLin = E.comap (S u) := by
    rw [hNS u, LinearMap.ker_comp, hq]
  have hrange (u : Fin k → ℂ) : LinearMap.range (S u) =
      Submodule.span ℂ (Set.range fun i ↦ σ i u) :=
    Fintype.range_linearCombination ℂ (fun i ↦ σ i u)
  have hinj (u : Fin k → ℂ) (hu : u ∈ W) : Function.Injective (S u) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp (hli u hu)
  have hmapker (u : Fin k → ℂ) : (LinearMap.ker (N u).mulVecLin).map (S u) =
      Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ E := by
    rw [hker u, Submodule.map_comap_eq, hrange u]
  -- analyticity of the matrix entries
  let L : (Fin (Module.finrank ℂ M) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ (M ⧸ E)) → ℂ) :=
    LinearMap.toContinuousLinearMap (q ∘ₗ (d1_coord M).symm.toLinearMap)
  have hL (x : M) : L (d1_coord M x) = q x := by
    change q ((d1_coord M).symm (d1_coord M x)) = q x
    rw [LinearEquiv.symm_apply_apply]
  have hM : ∀ a i, AnalyticOnNhd ℂ (fun u ↦ N u a i) W := by
    intro a i u hu
    have h1 : AnalyticAt ℂ (fun u ↦ L (d1_coord M (σ i u))) u :=
      L.analyticAt _ |>.comp (hσ i u hu)
    have h2 : AnalyticAt ℂ (fun u ↦ L (d1_coord M (σ i u)) a) u :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (Module.finrank ℂ (M ⧸ E)) ↦ ℂ) a
        |>.analyticAt _).comp h1
    have hfun : (fun u ↦ N u a i) = fun u ↦ L (d1_coord M (σ i u)) a := by
      funext v
      rw [hL]
      rfl
    rw [hfun]
    exact h2
  have hg : ∀ u ∈ W, Module.finrank ℂ (LinearMap.ker (N u).mulVecLin) = r := by
    intro u hu
    rw [← hr u hu, ← hmapker u]
    exact (Submodule.equivMapOfInjective (S u) (hinj u hu) _).finrank_eq
  obtain ⟨W', hW', hu₀', hWW, c, hc, hcW⟩ :=
    b63e_kernel_frame_of_nullity W hW N hM hg u₀ hu₀
  refine ⟨W', hW', hu₀', hWW, fun i u ↦ S u (c i u), ?_, ?_⟩
  · intro i u hu
    have hsum : (fun u ↦ d1_coord M (S u (c i u))) =
        fun u ↦ ∑ j, c i u j • d1_coord M (σ j u) := by
      funext v
      simp only [S, Fintype.linearCombination_apply, map_sum, map_smul]
    rw [hsum]
    refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
    have hcj : AnalyticAt ℂ (fun u ↦ c i u j) u :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j |>.analyticAt _).comp
        (hc i u hu)
    exact hcj.smul (hσ j u (hWW hu))
  · intro u hu
    obtain ⟨hcli, hcspan⟩ := hcW u hu
    refine ⟨?_, ?_⟩
    · exact hcli.map' (S u) (LinearMap.ker_eq_bot.mpr (hinj u (hWW hu)))
    · have hrng : (Set.range fun i ↦ S u (c i u)) = S u '' Set.range fun i ↦ c i u := by
        rw [← Set.range_comp]
        rfl
      rw [hrng, ← Submodule.map_span, hcspan, hmapker u]

end HodgeLean.Foundations.Program
