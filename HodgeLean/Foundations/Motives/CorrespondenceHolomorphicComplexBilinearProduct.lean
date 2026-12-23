module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProductComplexLinearity
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProductComplexLinearityRight

@[expose] public section

/-! # Complex bilinear structure on the actual holomorphic product
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The retained holomorphic multiplication with its checked complex bilinear structure. -/
def holomorphicHypercohomologyProductComplex (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (n m : ℕ) :
    H_dR^(n : ℤ)(X) →ₗ[ℂ] H_dR^(m : ℤ)(X) →ₗ[ℂ] H_dR^((n + m : ℕ) : ℤ)(X) where
  toFun a :=
    { toFun := holomorphicHypercohomologyProduct X n m a
      map_add' := (holomorphicHypercohomologyProduct X n m a).map_add
      map_smul' := fun c b => holomorphicHypercohomologyProduct_smul_right X n m c a b }
  map_add' a b := LinearMap.ext fun z =>
    LinearMap.congr_fun ((holomorphicHypercohomologyProduct X n m).map_add a b) z
  map_smul' c a := LinearMap.ext fun b =>
    holomorphicHypercohomologyProduct_smul_left X n m c a b

end HodgeLean.Foundations.Motives
