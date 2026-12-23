module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitLogarithmicRawPresheaf
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawZeroCoboundaryVertices
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicRationalZeroCochains

@[expose] public section

/-! The literal normalized exponential square for raw rational singular cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual raw logarithmic unit map retains the literal rational zero-cochain coboundary of every exponentiated holomorphic section.
Source: Voisin I, Theorem 11.31; Bredon, Sheaf Theory, III.1. -/
theorem exponential_unitLogarithmicRawCochain (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    (exponential X).hom ≫ unitLogarithmicRawCochainPresheaf X =
      holomorphicRationalZeroPresheaf X ≫
        singularCochainCoboundary ℚ (TopCat.of (ComplexPoint X)) 0 := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro f
  apply (singularCochainEquivSimplexFunction ℚ (TopCat.of (ComplexPoint X)) U 1).injective
  funext σ
  change singularCochainToSimplexFunction ℚ (TopCat.of (ComplexPoint X)) U 1
      (holomorphicUnitRawOneCochain X U.unop (expUnit X U.unop f)) σ =
    singularCochainToSimplexFunction ℚ (TopCat.of (ComplexPoint X)) U 1
      ((singularCochainCoboundary ℚ (TopCat.of (ComplexPoint X)) 0).app U
        (singularZeroCochainOfFunction ℚ (TopCat.of (ComplexPoint X)) U
          (fun x => rationalComplexRetraction (f.val x)))) σ
  exact (holomorphicUnitRawOneCochain_exp_eval X U.unop f σ).trans
    (rawZeroCoboundary_vertices (TopCat.of (ComplexPoint X)) U.unop
      (fun x => rationalComplexRetraction (f.val x)) σ).symm

#print axioms exponential_unitLogarithmicRawCochain
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
