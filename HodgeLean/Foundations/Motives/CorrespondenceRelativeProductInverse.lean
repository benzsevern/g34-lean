module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductAlexanderWhitney
public import HodgeLean.Foundations.Motives.CorrespondenceProductHomotopyNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceCokernelHomotopy

@[expose] public section

/-! # Original inverse product comparison on actual relative chain quotients
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original product inverse homotopy vanishes on the actual subspace
chains after projection to the original relative product quotient.
Source: Hatcher, Algebraic Topology, §3.2, relative Eilenberg--Zilber. -/
theorem rightProductPair_homotopy_zero (X : TopCat.{0}) (P : TopPair.{0})
    (i j : ℕ) :
    (((chainPairFunctor ℚ).obj (rightProductPair X P)).hom).f i ≫
      (productComparisonHomotopy X P.fst).hom i j ≫
        (cokernel.π (((chainPairFunctor ℚ).obj (rightProductPair X P)).hom)).f j = 0 := by
  have hn := productComparisonHomotopy_naturality (𝟙 X) P.map i j
  change (((chainPairFunctor ℚ).obj (rightProductPair X P)).hom).f i ≫
      (productComparisonHomotopy X P.fst).hom i j =
    (productComparisonHomotopy X P.snd).hom i j ≫
      (((chainPairFunctor ℚ).obj (rightProductPair X P)).hom).f j at hn
  rw [← Category.assoc, hn, Category.assoc]
  have hc : (((chainPairFunctor ℚ).obj (rightProductPair X P)).hom).f j ≫
      (cokernel.π (((chainPairFunctor ℚ).obj (rightProductPair X P)).hom)).f j = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      congrArg (fun k => k.f j) (cokernel.condition (((chainPairFunctor ℚ).obj (rightProductPair X P)).hom))
  rw [hc, comp_zero]

/-- The actual relative product comparison composite retains its original
absolute product composite under the original relative projection.
Source: Hatcher, Algebraic Topology, §3.2, relative Eilenberg--Zilber. -/
theorem rightRelativeProductComposite_quotient (X : TopCat.{0}) (P : TopPair.{0}) :
    relativeChainProjection ℚ (rightProductPair X P) ≫
        (rightRelativeAlexanderWhitney X P ≫ rightRelativeProductComparison X P) =
      (productAlexanderWhitney X P.fst ≫ tensorProductComparison X P.fst) ≫
        relativeChainProjection ℚ (rightProductPair X P) := by
  rw [← Category.assoc, rightRelativeAlexanderWhitney_quotient, Category.assoc,
    rightRelativeProductComparison_quotient, ← Category.assoc]

/-- The original relative Alexander--Whitney and cross comparisons compose
to the identity up to an actual homotopy on the original relative product complex.
Source: Hatcher, Algebraic Topology, §3.2, relative Eilenberg--Zilber. -/
def rightRelativeProductComparisonHomotopy (X : TopCat.{0}) (P : TopPair.{0}) :
    Homotopy (rightRelativeAlexanderWhitney X P ≫ rightRelativeProductComparison X P)
      (𝟙 ((relativeChainFunctor ℚ).obj (rightProductPair X P))) :=
  chainCokernelHomotopy ((chainPairFunctor ℚ).obj (rightProductPair X P)).hom
    (productComparisonHomotopy X P.fst) (rightProductPair_homotopy_zero X P)
    (rightRelativeAlexanderWhitney X P ≫ rightRelativeProductComparison X P) (𝟙 _)
    (rightRelativeProductComposite_quotient X P) (by
      change cokernel.π ((chainPairFunctor ℚ).obj (rightProductPair X P)).hom ≫ 𝟙 _ =
        𝟙 _ ≫ cokernel.π ((chainPairFunctor ℚ).obj (rightProductPair X P)).hom
      rw [Category.comp_id, Category.id_comp])

end HodgeLean.Foundations.Motives
