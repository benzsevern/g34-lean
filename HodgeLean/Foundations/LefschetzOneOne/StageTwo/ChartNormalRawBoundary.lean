module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ChartNormalRawBoundaryProofs

@[expose] public section

/-! The positive raw logarithmic boundary of the literal chart normal coordinate. -/

noncomputable section

open CategoryTheory AlgebraicTopology.Singular TopologicalSpace

namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The specified raw logarithmic boundary of a literal chart normal coordinate is the fixed chart normal coclass, through the retained open-support pair isomorphism.
Source: Voisin I, Theorem 11.31; HodgeConjecture chartNormalProjectionCoclass and openIntersectionPairIsoSupportComplement. -/
theorem chartNormal_raw_logarithmic_boundary (T : TopCat.{0})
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
        (chartNormalProjectionCoclass E 1 e (S : Set T) hS (W : Set T) hW) :=
  chartNormal_raw_logarithmic_boundary_aux T E e S hS W hW

example (T : TopCat.{0})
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
        (chartNormalProjectionCoclass E 1 e (S : Set T) hS (W : Set T) hW) :=
  chartNormal_raw_logarithmic_boundary T E e S hS W hW

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
