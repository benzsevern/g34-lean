module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorResolutionMap
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamStalkInjective
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveSheafComplexStalk
public import HodgeLean.Foundations.Motives.CorrespondencePresheafToSheafStalkQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceSheafifiedTensorQuasiIso

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Quasi-isomorphisms to termwise injective sheaf targets give a quasi-isomorphism from the actual filtered tensor source. -/
theorem filteredHolomorphicDeRhamTensorComparison_quasiIso
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom]
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ)
    [∀ n, Injective (I.X n)] [∀ n, Injective (J.X n)]
    (f : (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
      (filteredHolomorphicDeRhamPresheafComplex X d p) ⟶ I)
    (g : (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
      (filteredHolomorphicDeRhamPresheafComplex X d q) ⟶ J)
    [QuasiIso f] [QuasiIso g] :
    QuasiIso (filteredHolomorphicDeRhamTensorComparison X d p q I J f g) := by
  let Y := TopCat.of (ComplexPoint X)
  let K := filteredHolomorphicDeRhamPresheafComplex X d p
  let L := filteredHolomorphicDeRhamPresheafComplex X d q
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  let u := additivePresheafComplexToSheaf Y K I f
  let v := additivePresheafComplexToSheaf Y L J g
  letI : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (K.X n)) :=
    fun x n => filteredHolomorphicDeRhamPresheafComplex_stalk_injective X d p n x
  letI : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (L.X n)) :=
    fun x n => filteredHolomorphicDeRhamPresheafComplex_stalk_injective X d q n x
  letI : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj ((R.obj I).X n)) :=
    fun x n => injectiveAdditiveSheafComplex_stalk_term_injective Y I x n
  letI : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj ((R.obj J).X n)) :=
    fun x n => injectiveAdditiveSheafComplex_stalk_term_injective Y J x n
  exact additiveSheafifiedTensorComplexMap_quasiIso Y u v
    (fun x => additivePresheafComplexToSheaf_stalk_quasiIso Y K I f x)
    (fun x => additivePresheafComplexToSheaf_stalk_quasiIso Y L J g x)

end HodgeLean.Foundations.Motives
