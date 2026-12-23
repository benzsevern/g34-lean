module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCharts

@[expose] public section

/-! # Original product coordinates arranged for projection-normal slices -/
noncomputable section
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives

/-- The actual complex-linear permutation places target tangential
coordinates first and concatenates source and target normal coordinates. -/
def projectionProductCoordinates (n r c : ℕ) :
    ((Fin n → ℂ) × ((Fin r → ℂ) × (Fin c → ℂ))) ≃L[ℂ]
      ((Fin r → ℂ) × (Fin (n + c) → ℂ)) :=
  (ContinuousLinearEquiv.prodAssoc ℂ (Fin n → ℂ) (Fin r → ℂ) (Fin c → ℂ)).symm.trans
    (((ContinuousLinearEquiv.prodComm ℂ (Fin n → ℂ) (Fin r → ℂ)).prodCongr
      (ContinuousLinearEquiv.refl ℂ (Fin c → ℂ))).trans
      ((ContinuousLinearEquiv.prodAssoc ℂ (Fin r → ℂ) (Fin n → ℂ) (Fin c → ℂ)).trans
        ((ContinuousLinearEquiv.refl ℂ (Fin r → ℂ)).prodCongr (a3b5_appendCoordinatesEquiv n c))))

/-- The actual product chart with target tangential coordinates and the
original concatenated normal coordinates for projection slices.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4. -/
def projectionProductChart
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (n r c : ℕ)
    (l : OpenPartialHomeomorph M (Fin n → ℂ))
    (e : OpenPartialHomeomorph N ((Fin r → ℂ) × (Fin c → ℂ))) :
    OpenPartialHomeomorph (M × N) ((Fin r → ℂ) × (Fin (n + c) → ℂ)) :=
  (l.prod e).trans (projectionProductCoordinates n r c).toHomeomorph.toOpenPartialHomeomorph

end HodgeLean.Foundations.Motives
