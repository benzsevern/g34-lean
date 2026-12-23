module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularSimplexCoboundary

@[expose] public section

/-! Coefficient maps retain singular coboundaries. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Literal simplex coefficient maps commute with the actual singular coboundary.
Source: Hatcher, Algebraic Topology, §3.1. -/
theorem coefficients_comp_coboundary {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) (n : ℕ) :
    singularCochainCoboundary R X n ≫ presheafCoefficients f X (n + 1) =
      presheafCoefficients f X n ≫ singularCochainCoboundary S X n := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro φ
  apply (singularCochainEquivSimplexFunction S X U (n + 1)).injective
  change singularCochainToSimplexFunction S X U (n + 1)
    (simplexFunctionCoefficients f X U (n + 1) ((singularCochainCoboundary R X n).app U φ)) =
    singularCochainToSimplexFunction S X U (n + 1)
      ((singularCochainCoboundary S X n).app U (simplexFunctionCoefficients f X U n φ))
  rw [simplexFunctionCoefficients_eval]
  funext s
  rw [simplexFunction_coboundary, simplexFunction_coboundary, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, simplexFunctionCoefficients_eval]

#print axioms coefficients_comp_coboundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
