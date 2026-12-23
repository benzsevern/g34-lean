module
-- shake: keep-all

public import HodgeLean.Foundations.Program.RelativeTorusProjection
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodHolomorphicFrame
public import HodgeLean.Foundations.Program.G34Native.BoundaryUniversalFamily

/-! The analytic ambient quotient of the actual marked period fibres. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry HodgeLean.Papers
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4

local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

/-- The same integral lattice labels every period fibre.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
abbrev latticeSystem : b2_LatticeLocalSystem PeriodBase :=
  b2_constLocalSystem PeriodBase Λ

example (τ : PeriodBase) : latticeSystem.fiber τ = Λ := rfl

/-- The normalized graph filtration of the retained Weil fibre.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
abbrev filtration (τ : PeriodBase) : Submodule ℂ (latticeSystem.cFiber τ) :=
  weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 τ)

example (τ : PeriodBase) :
    filtration τ = weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 τ) := rfl

private theorem weightOne (τ : PeriodBase) : b2_IsWeightOne Λ (filtration τ) :=
  weil_period_weight_one (weil_period_diag 3 1) (weil_period_normalization 3 1)
    (weil_period_normalization_ne 3 1 (by norm_num))
    (weil_period_normalization_sign 3 1 (by norm_num)) τ

private theorem holomorphicFiltration :
    latticeSystem.IsHolomorphicSubbundle PeriodModel filtration :=
  b2_const_span_isHolomorphicSubbundle (E := PeriodModel) (B := PeriodBase) Λ
    (fun i τ ↦ weil_period_frame (weil_period_normalization 3 1) (wtr_toMat 4 τ) i)
    (weil_period_frame_holomorphicOn (weil_period_normalization 3 1))

/-- The full-domain relative quotient by the retained integral period lattice.
Source: Griffiths, Publ. Math. IHES 38 (1970), §7(c); van Geemen, LNM 1594, §§5.7–5.11. -/
abbrev TotalSpace : Type := b2_totalSpace (B := PeriodBase) latticeSystem filtration

example : TopologicalSpace TotalSpace := inferInstance

/-- The structural projection of the relative quotient.
Source: Griffiths, Publ. Math. IHES 38 (1970), §7(c). -/
abbrev projection : TotalSpace → PeriodBase := b2_proj (B := PeriodBase) latticeSystem filtration

example (τ : PeriodBase) (t : b2_fiberTorus latticeSystem filtration τ) :
    projection (b2_fiberIncl latticeSystem filtration τ t) = τ := rfl

/-- The quotient projection is proper by the fixed weight-one lattice.
Source: Griffiths, Publ. Math. IHES 38 (1970), §7(c). -/
theorem projection_isProperMap : IsProperMap projection :=
  b2_proj_isProperMap (E := PeriodModel) (B := PeriodBase) latticeSystem filtration weightOne

private theorem atlasWithFlatTrivExists :
    ∃ cs : ChartedSpace (PeriodModel × (Fin 8 → ℂ)) TotalSpace,
      letI := cs
      IsManifold 𝓘(ℂ, PeriodModel × (Fin 8 → ℂ)) ω TotalSpace ∧
      ContMDiff 𝓘(ℂ, PeriodModel × (Fin 8 → ℂ)) 𝓘(ℂ, PeriodModel) ω projection ∧
      ∀ (U : TopologicalSpace.Opens PeriodBase) (hU : IsSimplyConnected (U : Set PeriodBase))
        (b₀ : U),
        ContMDiff
          (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Fin (Module.finrank ℂ (latticeSystem.cFiber (b₀ : PeriodBase))) → ℂ))
          𝓘(ℂ, PeriodModel × (Fin 8 → ℂ)) ω
          (fun p : U × (Fin (Module.finrank ℂ (latticeSystem.cFiber (b₀ : PeriodBase))) → ℂ) ↦
            b2_flatTriv latticeSystem filtration U hU b₀
              (p.1, (b2_coord (latticeSystem.cFiber (b₀ : PeriodBase))).symm p.2)) := by
  have rank (τ : PeriodBase) : Module.finrank ℤ (latticeSystem.fiber τ) = 2 * 8 := by
    change Module.finrank ℤ Λ = 2 * 8
    simp only [weil_period_lattice_rank, Fintype.card_sum, Fintype.card_fin]
  obtain ⟨cs, hcs⟩ := b2_totalSpace_complexManifold (E := PeriodModel) (B := PeriodBase)
    latticeSystem filtration holomorphicFiltration weightOne 8 rank
  exact ⟨cs, hcs.1, hcs.2.1, hcs.2.2.2.2⟩

/-- Select the quotient atlas furnished by the relative torus construction.
Source: Griffiths, Publ. Math. IHES 38 (1970), §7(c); Huybrechts, Complex Geometry, §2.3. -/
@[no_expose] def atlas : ChartedSpace (PeriodModel × (Fin 8 → ℂ)) TotalSpace := Classical.choose atlasWithFlatTrivExists

/-- The chosen atlas makes the structural projection holomorphic.
Source: Griffiths, Publ. Math. IHES 38 (1970), §7(c). -/
theorem atlas_spec : letI := atlas
    IsManifold 𝓘(ℂ, PeriodModel × (Fin 8 → ℂ)) ω TotalSpace ∧
      ContMDiff 𝓘(ℂ, PeriodModel × (Fin 8 → ℂ)) 𝓘(ℂ, PeriodModel) ω projection :=
  ⟨(Classical.choose_spec atlasWithFlatTrivExists).1, (Classical.choose_spec atlasWithFlatTrivExists).2.1⟩

/-- The flat quotient maps into the selected atlas are holomorphic in local lattice coordinates.
Source: the flat trivialization clause of `b2_totalSpace_complexManifold`. -/
theorem atlas_flatTriv : letI := atlas
    ∀ (U : TopologicalSpace.Opens PeriodBase) (hU : IsSimplyConnected (U : Set PeriodBase))
        (b₀ : U),
        ContMDiff
          (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Fin (Module.finrank ℂ (latticeSystem.cFiber (b₀ : PeriodBase))) → ℂ))
          𝓘(ℂ, PeriodModel × (Fin 8 → ℂ)) ω
          (fun p : U × (Fin (Module.finrank ℂ (latticeSystem.cFiber (b₀ : PeriodBase))) → ℂ) ↦
            b2_flatTriv latticeSystem filtration U hU b₀
              (p.1, (b2_coord (latticeSystem.cFiber (b₀ : PeriodBase))).symm p.2)) :=
  (Classical.choose_spec atlasWithFlatTrivExists).2.2

example : letI := atlas
    IsManifold 𝓘(ℂ, PeriodModel × (Fin 8 → ℂ)) ω TotalSpace :=
  atlas_spec.1

/-- Theta identifies the quotient torus with the selected algebraic complex points.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Theorem 4.5.1. -/
@[no_expose] def theta (τ : PeriodBase) :
    b2_fiberTorus (B := PeriodBase) latticeSystem filtration τ ≃ₜ
      ComplexPoint (boundary_g34_universalFamily.univ τ).X := by
  rw [boundary_g34_universalFamily_fibres]
  exact b5_thetaEquiv Λ (filtration τ) (weightOne τ) (weil_period_E (weil_period_diag 3 1))
    (weil_period_riemann (weil_period_diag 3 1) (weil_period_normalization 3 1)
      (weil_period_normalization_sign 3 1 (by norm_num)) τ)

example (τ : PeriodBase) : Continuous (theta τ).symm := (theta τ).symm.continuous

/-- Send a point of the retained algebraic fibre into the ambient quotient using inverse theta.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Theorem 4.5.1. -/
def fibrePoint (τ : PeriodBase) (x : ComplexPoint (boundary_g34_universalFamily.univ τ).X) :
    {y : TotalSpace // projection y = τ} :=
  ⟨b2_fiberIncl (B := PeriodBase) latticeSystem filtration τ ((theta τ).symm x), rfl⟩

example (τ : PeriodBase) (x : ComplexPoint (boundary_g34_universalFamily.univ τ).X) :
    projection (fibrePoint τ x).val = τ := (fibrePoint τ x).property

/-- Inverse theta followed by the analytic fibre inclusion is an embedding.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Theorem 4.5.1. -/
theorem fibrePoint_val_isEmbedding (τ : PeriodBase) :
    Topology.IsEmbedding (fun x ↦ (fibrePoint τ x).val) :=
  (b2_fiberIncl_isEmbedding (E := PeriodModel) (B := PeriodBase) latticeSystem filtration holomorphicFiltration
    weightOne τ).comp (theta τ).symm.isEmbedding

example (τ : PeriodBase) : Function.Injective (fun x ↦ (fibrePoint τ x).val) :=
  (fibrePoint_val_isEmbedding τ).injective

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
