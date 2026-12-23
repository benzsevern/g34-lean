module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FunctionalRawComplex
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.GlobalSingularCoefficients

@[expose] public section

/-! Literal coefficients commute with the functional-to-raw complex identification. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The functional/raw complex identification retains the actual coefficient homomorphism. -/
theorem functionalRawIso_coefficients {R S : Type} [CommRing R] [CommRing S]
    (g : R →+ S) (X : TopCat.{0}) :
    ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).map
        (functionalCoefficientMap (TopOpenSingularChainComplex ℤ X)
          (ModuleCat.ofHom g.toIntLinearMap)) ≫ (functionalRawIso S X).hom =
      (functionalRawIso R X).hom ≫ globalRawCoefficients g X := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro φ
  change (OpenChains ℤ X (op ⊤) n →ₗ[ℤ] R) at φ
  apply (singularCochainEquivSimplexFunction S X (op ⊤) n).injective
  funext s
  change singularCochainToSimplexFunction S X (op ⊤) n
      (functionalOpenEquiv S X (op ⊤) n (g.toIntLinearMap.comp φ)) s =
    singularCochainToSimplexFunction S X (op ⊤) n
      (simplexFunctionCoefficients g X (op ⊤) n
        (functionalOpenEquiv R X (op ⊤) n φ)) s
  rw [functionalOpenEquiv_eval, simplexFunctionCoefficients_eval]
  change g (φ (singularChainOfSimplex ℤ X (op ⊤) n s)) =
    g (singularCochainToSimplexFunction R X (op ⊤) n
      (functionalOpenEquiv R X (op ⊤) n φ) s)
  rw [functionalOpenEquiv_eval]

#print axioms functionalRawIso_coefficients
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
