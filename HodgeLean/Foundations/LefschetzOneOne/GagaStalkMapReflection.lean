module

public import HodgeLean.Foundations.LefschetzOneOne.GagaFaithfullyFlatReflection
public import HodgeLean.Foundations.LefschetzOneOne.GagaNativeRingValuedFlat
public import HodgeLean.Foundations.LefschetzOneOne.GagaStalkBaseChangeFrames

@[expose] public section

/-! # Actual algebraic stalk invertibility detected by analytic module arrows -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne.StalkBaseChange
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : AlgebraicGeometry.ComplexPoint X)
local instance reflectionSourceCommRing : CommRing (sourceRing X p) := sourceCommRing X p
local instance reflectionTargetCommRing : CommRing (targetRing X p) := targetCommRing X p

/-- Invertible actual tensor comparisons detect algebraic stalk invertibility from an analytic isomorphism. -/
theorem algebraic_stalkMap_isIso_of_analytic {M N : X.left.Modules} (f : M ⟶ N)
    [IsIso ((comparison X p).app M)] [IsIso ((comparison X p).app N)]
    [IsIso ((analytifyModules X).map f)] :
    IsIso ((sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).map f) := by
  haveI : IsIso ((targetFunctor X p).map f) :=
    inferInstanceAs (IsIso ((sheafModuleStalkFunctor (analyticRing X) p).map
      ((analytifyModules X).map f)))
  have he : (sourceFunctor X p).map f = (comparison X p).app M ≫
      (targetFunctor X p).map f ≫ inv ((comparison X p).app N) := by
    rw [← Category.assoc, ← (comparison X p).naturality f, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  haveI : IsIso ((sourceFunctor X p).map f) := by rw [he]; infer_instance
  haveI : IsIso ((ModuleCat.extendScalars (analytificationScalarStalkMap X p)).map
      ((sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).map f)) :=
    inferInstanceAs (IsIso ((sourceFunctor X p).map f))
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension X.hom
  letI := hd
  exact module_extendScalars_reflects_isIso_of_composite
    (analytificationScalarStalkMap X p) (holomorphicStalk_nativeAnalyticGerm X d p)
    (nativeAnalytificationScalarStalk_faithfullyFlat X d p)
    ((sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).map f)

/-- Analytification detects the actual stalk isomorphism of every specified algebraic line arrow. -/
theorem algebraic_line_stalkMap_isIso_of_analytic
    (M N : Curves.Picard.LineBundles.Line X.left) (f : M.module ⟶ N.module)
    [IsIso ((analytifyModules X).map f)] :
    IsIso ((sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).map f) := by
  letI := comparison_line_isIso X p M
  letI := comparison_line_isIso X p N
  exact algebraic_stalkMap_isIso_of_analytic X p f

#print axioms algebraic_line_stalkMap_isIso_of_analytic

#print axioms algebraic_stalkMap_isIso_of_analytic
end HodgeLean.Foundations.LefschetzOneOne.StalkBaseChange
