module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodGraphQuotientProofs

/-!
Graph elimination, holomorphy and fibre comparison on the fixed marked family.
Implication from the normalized graph filtration, the selected quotient atlas and the retained theta equivalence.
The relative polarization and its section spaces remain later constructions.
-/

public section

noncomputable section

open HodgeLean.Papers
open scoped ContDiff Manifold TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Index" => Fin 4 ⊕ Fin 4
local notation "Cover" => Index → ℂ
local notation "Ambient" => ℂ ⊗[ℤ] weil_period_Lattice Index

/-- Graph elimination removes exactly the component in the fixed complementary directions.
Source: `weil_period_spectral_frame_left`, `weil_period_spectral_frame_right` and `weil_period_spectral_eigen`. -/
theorem graphQuotientCoordinates_remainder_mem (τ : PeriodBase) (v : Ambient) :
    v - graphQuotientLift (graphQuotientCoordinates τ v) ∈ filtration τ :=
  graphQuotientCoordinates_remainder_mem_aux τ v

example (τ : PeriodBase) (v : Ambient) :
    v - graphQuotientLift (graphQuotientCoordinates τ v) ∈ filtration τ :=
  graphQuotientCoordinates_remainder_mem τ v

/-- The graph cover is holomorphic for the atlas selected by `atlasWithFlatTrivExists`.
Source: `atlas_flatTriv` and `b2a_const_flatTransport`. -/
theorem graphTorusCover_contMDiff : letI := atlas
    ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover))
      𝓘(ℂ, PeriodModel × (Fin 8 → ℂ)) ω graphTorusCover :=
  graphTorusCover_contMDiff_aux

example : letI := atlas
    ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover))
      𝓘(ℂ, PeriodModel × (Fin 8 → ℂ)) ω graphTorusCover :=
  graphTorusCover_contMDiff

/-- The graph cover recovers the retained theta point in the projection fibre.
Source: `graphQuotientCoordinates_remainder_mem` and the inverse identity for `theta`. -/
theorem graphTorusCover_fibrePoint (τ : PeriodBase) (v : Ambient) :
    graphTorusCover (τ, graphQuotientCoordinates τ v) =
      (fibrePoint τ (theta τ (QuotientAddGroup.mk ((filtration τ).mkQ v)))).val :=
  graphTorusCover_fibrePoint_aux τ v

example (τ : PeriodBase) (v : Ambient) :
    graphTorusCover (τ, graphQuotientCoordinates τ v) =
      (fibrePoint τ (theta τ (QuotientAddGroup.mk ((filtration τ).mkQ v)))).val :=
  graphTorusCover_fibrePoint τ v

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
