module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafificationIso
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoffInclusion

@[expose] public section

/-! # Actual sheafification of cutoff inclusions
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual cutoff comparison commutes with the original inclusion into the sheaf complex. -/
theorem filteredHolomorphicDeRhamSheafificationIso_inclusion
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom] (p : ℕ) :
    (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (naturalCochainCutoffInclusion (holomorphicDeRhamPresheafComplex X d) p) ≫
        (holomorphicDeRhamSheafificationIso X d).hom =
      (filteredHolomorphicDeRhamSheafificationIso X d p).hom ≫
        naturalCochainCutoffInclusion (holomorphicDeRhamComplex X d) p := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsTruncGE := deRhamUpNatCutoffIsTruncGE p
  let F := additiveSheafificationFunctor (TopCat.of (ComplexPoint X))
  let K := holomorphicDeRhamPresheafComplex X d
  let i := holomorphicDeRhamSheafificationIso X d
  change (F.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (HomologicalComplex.stupidTruncInclusion K e) ≫ i.hom =
    ((mapStupidTruncCanonicalIso F K e).hom ≫
      HomologicalComplex.stupidTruncMap i.hom e) ≫
      HomologicalComplex.stupidTruncInclusion (holomorphicDeRhamComplex X d) e
  rw [mapStupidTruncCanonicalIso_inclusion F K e]
  simp only [Category.assoc, HomologicalComplex.stupidTruncMap_comp_stupidTruncInclusion]
  rfl

end HodgeLean.Foundations.Motives
