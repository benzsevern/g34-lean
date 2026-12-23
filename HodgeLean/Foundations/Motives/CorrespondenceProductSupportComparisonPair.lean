module

public import HodgeLean.Foundations.Motives.CorrespondenceProductSingularComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSupportNaturality

@[expose] public section

/-! # Actual support pairs under the original complex-point product comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives

/-- The actual inverse product homeomorphism retains the original support
complement in its original ambient product pair.
Source: Serre, GAGA, §2; Hatcher, Algebraic Topology, §2.1. -/
def productSupportComparisonPair (X Y : Over (Spec ↧ℂ))
    (S : Set (ComplexPoint (gagam_product X Y))) :
    TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y))
      ((complexPointProdHomeomorph X Y) '' S)ᶜ ⟶
      TopPair.ofSubset (X := TopCat.of (ComplexPoint (gagam_product X Y))) Sᶜ :=
  TopPair.ofSubsetHom
    (TopCat.ofHom ⟨(complexPointProdHomeomorph X Y).symm,
      (complexPointProdHomeomorph X Y).symm.continuous⟩)
    (fun x hx hmem => hx ⟨(complexPointProdHomeomorph X Y).symm x, hmem,
      (complexPointProdHomeomorph X Y).apply_symm_apply x⟩)

end HodgeLean.Foundations.Motives
