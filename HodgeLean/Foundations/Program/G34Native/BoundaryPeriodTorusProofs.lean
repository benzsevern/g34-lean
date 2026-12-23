module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorusDefs

@[expose] public section

noncomputable section

open AlgebraicGeometry HodgeLean.Papers Topology
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4

theorem fibrePoint_isHomeomorph_aux (τ : PeriodBase) : IsHomeomorph (fibrePoint τ) := by
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨?_, ?_⟩
  · exact (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      (fibrePoint_val_isEmbedding τ)
  · rintro ⟨⟨b, t⟩, hb⟩
    change b = τ at hb
    subst b
    refine ⟨theta τ t, Subtype.ext ?_⟩
    change b2_fiberIncl latticeSystem filtration τ ((theta τ).symm (theta τ t)) =
      b2_fiberIncl latticeSystem filtration τ t
    rw [(theta τ).symm_apply_apply]

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
