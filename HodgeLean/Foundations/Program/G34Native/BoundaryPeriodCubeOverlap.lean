module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodCubeOverlapProofs

/-! Implication from the retained cubic basis presentations at a shared period.
This gives pointwise coordinate compatibility for subsequent projective gluing.

 -/

@[expose] public section

noncomputable section

open HodgeLean.Papers Module
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ

/-- A target evaluation vector is obtained by expanding each target section in the source basis.
Source: `graphCubeLocalFrame_exists`, Mathlib `Basis.sum_repr`, and linearity of section evaluation. -/
theorem graphCubeOverlap_apply {a b p : PeriodBase}
    (A : GraphCubeFrameData a) (B : GraphCubeFrameData b)
    (ha : p ∈ A.domain) (hb : p ∈ B.domain) (z : Cover) :
    (graphCubeOverlapMatrix A B ha hb).mulVec (A.values (⟨p, ha⟩, z)) =
      B.values (⟨p, hb⟩, z) :=
  graphCubeOverlap_apply_aux A B ha hb z

example {a b p : PeriodBase}
    (A : GraphCubeFrameData a) (B : GraphCubeFrameData b)
    (ha : p ∈ A.domain) (hb : p ∈ B.domain) (z : Cover) :
    (graphCubeOverlapMatrix A B ha hb).mulVec (A.values (⟨p, ha⟩, z)) =
      B.values (⟨p, hb⟩, z) :=
  graphCubeOverlap_apply A B ha hb z

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
