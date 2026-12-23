module

public import HodgeLean.Foundations.Motives.CorrespondenceCutoffImageInjective
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafStalkInjective
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveStalkFunctorAdditive

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Every term of the actual filtered holomorphic presheaf complex has injective stalks. -/
theorem filteredHolomorphicDeRhamPresheafComplex_stalk_injective
    (X : Over (Spec ↧ℂ)) (d p n : ℕ) [SmoothOfRelativeDimension d X.hom]
    (x : ComplexPoint X) :
    Injective ((additivePresheafStalkFunctor (TopCat.of (ComplexPoint X)) x).obj
      ((filteredHolomorphicDeRhamPresheafComplex X d p).X n)) := by
  let F := additivePresheafStalkFunctor (TopCat.of (ComplexPoint X)) x
  letI : ∀ i, Injective (F.obj ((holomorphicDeRhamPresheafComplex X d).X i)) :=
    fun i => holomorphicDeRhamPresheaf_stalk_injective X d i x
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsRelIff := deRhamUpNatCutoffIsRelIff p
  exact functor_stupidTrunc_X_injective F (holomorphicDeRhamPresheafComplex X d) e n

end HodgeLean.Foundations.Motives
