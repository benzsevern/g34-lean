module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularGlobalCohomology
public import HodgeLean.Foundations.Motives.CorrespondenceSingularForgottenCocycleClass

@[expose] public section

/-! # Evaluation of the retained global singular comparison on cocycles
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The retained global singular comparison sends a cocycle class to the class of its actual compared cocycle. -/
theorem singularGlobalCohomologyMap_cocycle (Y : TopCat.{0}) (n : ℕ)
    (a : Cocycle ℚ (TopCat.toSSet.obj Y) n) :
    singularGlobalCohomologyMap Y n (HodgeLean.Foundations.Singular.cohomologyClass Y n a) =
      (AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℚ Y).homologyπ n
        (HomologicalComplex.cyclesMap (HodgeLean.Foundations.Program.singularGlobalComparison Y) n
          (singularForgottenCocycleCycle ℚ Y n a)) := by
  unfold singularGlobalCohomologyMap
  dsimp only [AddMonoidHom.comp_apply]
  exact (congrArg (HomologicalComplex.homologyMap
    (HodgeLean.Foundations.Program.singularGlobalComparison Y) n)
    (singularForgottenCocycleCycle_class ℚ Y n a)).trans (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (HodgeLean.Foundations.Program.singularGlobalComparison Y) n)
      (singularForgottenCocycleCycle ℚ Y n a))

end HodgeLean.Foundations.Motives
