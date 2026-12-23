module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralGlobalComparison

@[expose] public section

/-! Literal coefficient maps on singular cochain presheaves. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- A coefficient homomorphism acts pointwise on functions on singular simplices.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def simplexFunctionCoefficients {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) (U : (Opens X)ᵒᵖ) (n : ℕ) :
    OpenCochains R X U n →+ OpenCochains S X U n :=
  (singularCochainEquivSimplexFunction S X U n).symm.toAddMonoidHom.comp
    ((AddMonoidHom.pi fun s : OpenSimplex X U n => f.comp (Pi.evalAddMonoidHom _ s)).comp
      (singularCochainEquivSimplexFunction R X U n).toAddMonoidHom)

/-- The coefficient map has the prescribed value on every basis simplex. -/
theorem simplexFunctionCoefficients_eval {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) (U : (Opens X)ᵒᵖ) (n : ℕ)
    (φ : OpenCochains R X U n) :
    singularCochainToSimplexFunction S X U n (simplexFunctionCoefficients f X U n φ) =
      fun s => f (singularCochainToSimplexFunction R X U n φ s) := by
  change (singularCochainEquivSimplexFunction S X U n)
    ((singularCochainEquivSimplexFunction S X U n).symm _) = _
  exact (singularCochainEquivSimplexFunction S X U n).apply_symm_apply _

/-- Singular presheaf coefficient maps preserve the literal restriction maps.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def presheafCoefficients {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) (n : ℕ) :
    singularCochainPresheaf R X n ⟶ singularCochainPresheaf S X n where
  app U := AddCommGrpCat.ofHom (simplexFunctionCoefficients f X U n)
  naturality {U V} i := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro φ
    apply (singularCochainEquivSimplexFunction S X V n).injective
    change singularCochainToSimplexFunction S X V n
      (simplexFunctionCoefficients f X V n ((singularCochainPresheaf R X n).map i φ)) =
      singularCochainToSimplexFunction S X V n
        ((singularCochainPresheaf S X n).map i (simplexFunctionCoefficients f X U n φ))
    rw [singularCochainToSimplexFunction_naturality]
    rw [simplexFunctionCoefficients_eval, simplexFunctionCoefficients_eval,
      singularCochainToSimplexFunction_naturality]
    rfl

#print axioms presheafCoefficients
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
