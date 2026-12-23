module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodCubeOverlapDefs

/-! Proofs for the change of cubic coordinates at a shared period. -/

@[expose] public section

noncomputable section

open HodgeLean.Papers Module
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ

theorem graphCubeOverlap_apply_aux {a b p : PeriodBase}
    (A : GraphCubeFrameData a) (B : GraphCubeFrameData b)
    (ha : p ∈ A.domain) (hb : p ∈ B.domain) (z : Cover) :
    (graphCubeOverlapMatrix A B ha hb).mulVec (A.values (⟨p, ha⟩, z)) =
      B.values (⟨p, hb⟩, z) := by
  let source := A.basis ⟨p, ha⟩
  let target := B.basis ⟨p, hb⟩
  let gauge := graphPolarizationGauge p z ^ 3
  let eval := gauge • b54_sectionEval (weil_period_Lattice (Fin 4 ⊕ Fin 4))
    (filtration p) (graphPolarization_weightOne p) (weil_period_E (weil_period_diag 3 1))
    (graphThetaCoordinates p z)
  have sourceValue (i : Fin (A.n + 1)) : A.values (⟨p, ha⟩, z) i = eval (source i) :=
    A.evaluation ⟨p, ha⟩ z i
  funext j
  have targetValue : B.values (⟨p, hb⟩, z) j = eval (target j) :=
    B.evaluation ⟨p, hb⟩ z j
  rw [Matrix.mulVec, dotProduct, targetValue]
  change ∑ i, source.repr (target j) i * A.values (⟨p, ha⟩, z) i = eval (target j)
  have h := congrArg (fun s ↦ eval s) (source.sum_repr (target j))
  simpa only [map_sum, map_smul, smul_eq_mul, sourceValue] using h

#print axioms graphCubeOverlap_apply_aux

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
