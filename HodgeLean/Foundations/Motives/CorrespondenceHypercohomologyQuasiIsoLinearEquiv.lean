module

public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The map induced by an actual quasi-isomorphism is an integer-linear equivalence on hypercohomology. -/
def hypercohomologyQuasiIsoLinearEquiv (X : Over (Spec ↧ℂ))
    {K L : CochainComplex (AnalyticAdditiveSheaf X) ℤ} (f : K ⟶ L) [QuasiIso f] (n : ℤ) :
    ℍ^n(X; K) ≃ₗ[ℤ] ℍ^n(X; L) :=
  LinearEquiv.ofBijective (hypercohomologyMap X f n).toIntLinearMap
    (Localization.SmallShiftedHom.postcompEquiv f
      (by change QuasiIso f; infer_instance) (a := n)).bijective

end HodgeLean.Foundations.Motives
