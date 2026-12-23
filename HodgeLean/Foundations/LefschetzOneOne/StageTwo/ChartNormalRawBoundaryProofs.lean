module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ComplexNormalCoordinateUnit
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawRelativeBoundary
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawOneClass
public import HodgeConjecture.Definitions.AlgebraicTopology.Support.SingularSectionCohomology

import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ComplexNormalRawBoundary

@[expose] public section

/-! The positive raw logarithmic boundary of the literal chart normal coordinate. -/

noncomputable section

open CategoryTheory AlgebraicTopology.Singular TopologicalSpace

namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The specified raw logarithmic boundary of a literal chart normal coordinate is the fixed chart normal coclass, through the retained open-support pair isomorphism.
Source: Voisin I, Theorem 11.31; HodgeConjecture chartNormalProjectionCoclass and openIntersectionPairIsoSupportComplement. -/
theorem chartNormal_raw_logarithmic_boundary_aux (T : TopCat.{0})
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph T (E × (Fin 1 → ℂ))) (S : Closeds T)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (W : Opens T) (hW : (W : Set T) ⊆ e.source) :
    let j := (openIntersectionPairIsoSupportComplement T (S : Set T) S.isClosed W).hom
    let f := j ≫ chartNormalProjectionPair E 1 e (S : Set T) hS (W : Set T) hW
    rawOneRelativeBoundary T (Opens.infLELeft W S.compl)
      (logarithmicRawOneClass T (W ⊓ S.compl)
        (complexNormalCoordinateUnit.comp (TopPair.Hom.snd f).hom)) =
      relativeCohomologyMap ℚ 2 j
        (chartNormalProjectionCoclass E 1 e (S : Set T) hS (W : Set T) hW) := by
  let j := (openIntersectionPairIsoSupportComplement T (S : Set T) S.isClosed W).hom
  let g := chartNormalProjectionPair E 1 e (S : Set T) hS (W : Set T) hW
  let c := normalizedRelativeCoclass (standardComplexLocalClass ℚ 1)
    (standardComplexLocalClass_ne_zero_for_chart 1)
  refine (complexNormal_raw_boundary_normalized T (Opens.infLELeft W S.compl)
    (j ≫ g)).trans ?_
  change relativeCohomologyMap ℚ 2 (j ≫ g) c =
    relativeCohomologyMap ℚ 2 j (relativeCohomologyMap ℚ 2 g c)
  rw [relativeCohomologyMap_comp, LinearMap.comp_apply]

#print axioms chartNormal_raw_logarithmic_boundary_aux

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
