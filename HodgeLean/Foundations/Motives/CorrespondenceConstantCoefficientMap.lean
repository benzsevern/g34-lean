module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafComplex

@[expose] public section

/-! # Actual coefficient maps of constant presheaves
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives

/-- A ring homomorphism induces its actual map of constant additive presheaves. -/
def constantAdditivePresheafMap {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (Y : TopCat.{0}) :
    TopCat.Presheaf.const Y (AddCommGrpCat.of R) ⟶ TopCat.Presheaf.const Y (AddCommGrpCat.of S) :=
  (Functor.const (Opens Y)ᵒᵖ).map (AddCommGrpCat.ofHom φ.toAddMonoidHom)

/-- The same actual coefficient map on the constant degree-zero presheaf complexes. -/
def constantAdditivePresheafComplexMap {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (Y : TopCat.{0}) :
    constantAdditivePresheafComplex Y (AddCommGrpCat.of R) ⟶
      constantAdditivePresheafComplex Y (AddCommGrpCat.of S) :=
  (CochainComplex.single₀ (TopCat.Presheaf AddCommGrpCat.{0} Y)).map (constantAdditivePresheafMap φ Y)

end HodgeLean.Foundations.Motives
