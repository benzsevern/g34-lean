module

public import HodgeLean.Foundations.Motives.CorrespondenceGlobalCycleIntegerExtensionSection
public import HodgeLean.Foundations.Motives.CorrespondenceSingularForgottenCocycleInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceSingularTopOpenCocycle
public import HodgeLean.Foundations.Motives.CorrespondencePresheafSheafifiedGlobalCycle
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleClosedSectionEquiv
public import HodgeLean.Foundations.Program.SingularGlobalPullback

@[expose] public section

/-! # The actual singular integer cocycle comparison
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained global cochain comparison and integer extension give the actual sheafified top-open cocycle. -/
theorem singularIntegerCocycle_comparison (Y : TopCat.{0}) (n : ℕ)
    (a : Cocycle ℚ (TopCat.toSSet.obj Y) n) :
    globalCycleIntegerExtension Y (AlgebraicTopology.Singular.singularCochainSheafComplex ℚ Y) n
      (HomologicalComplex.cyclesMap (HodgeLean.Foundations.Program.singularGlobalComparison Y) n
        (singularForgottenCocycleCycle ℚ Y n a)) =
    presheafSheafifiedGlobalCycle Y (AlgebraicTopology.Singular.singularCochainPresheafComplex ℚ Y) n
      (singularTopOpenCocycle ℚ Y n a).1 (by
        rw [AlgebraicTopology.Singular.singularCochainPresheafComplex_d]
        exact (singularTopOpenCocycle ℚ Y n a).2) := by
  apply (extendedGlobalCycleSectionAddEquiv Y
    (AlgebraicTopology.Singular.singularCochainSheafComplex ℚ Y) n).injective
  apply Subtype.ext
  change extendedGlobalCycleSection Y _ n _ = extendedGlobalCycleSection Y _ n _
  rw [globalCycleIntegerExtension_section]
  let K := AlgebraicTopology.Singular.singularCochainPresheafComplex ℚ Y
  let b := singularTopOpenCocycle ℚ Y n a
  have hb : (K.d n (n + 1)).app (op ⊤) b.1 = 0 := by
    rw [AlgebraicTopology.Singular.singularCochainPresheafComplex_d]
    exact b.2
  have hr : extendedGlobalCycleSection Y ((additiveSheafificationComplexFunctor Y).obj K) n
      (presheafSheafifiedGlobalCycle Y K n b.1 hb) =
      ((additivePresheafComplexSheafificationUnit Y K).f n).app (op ⊤) b.1 :=
    extendedGlobalCycleOfSection_section _ _ _ _ _
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (HodgeLean.Foundations.Program.singularGlobalComparison Y) n)
      (singularForgottenCocycleCycle ℚ Y n a)
  change _ = (HodgeLean.Foundations.Program.singularGlobalComparison Y).f n
    (((((forget₂ (ModuleCat ℚ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
      (AlgebraicTopology.Singular.SingularCochainComplex ℚ Y)).iCycles n)
        (singularForgottenCocycleCycle ℚ Y n a)) at h
  rw [singularForgottenCocycleCycle_iCycles] at h
  exact h.trans ((HodgeLean.Foundations.Program.singularGlobalComparison_apply Y n a.1).trans hr.symm)

end HodgeLean.Foundations.Motives
