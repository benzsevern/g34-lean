module

public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytificationStalkBaseChange
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public section

/-! # Naturality of the actual tensor comparison for analytification -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne.StalkBaseChange
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : AlgebraicGeometry.ComplexPoint X)

/-- The actual algebraic scalar stalk, read in the ring-valued category. -/
abbrev sourceRing := ↑(TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of X.left)
  X.left.ringCatSheaf.obj p.underlying)
/-- The actual holomorphic scalar stalk, read in the ring-valued category. -/
abbrev targetRing := ↑(TopCat.Presheaf.stalk (C := RingCat)
  (X := TopCat.of (AlgebraicGeometry.ComplexPoint X)) (analyticRing X).obj p)

local instance sourceCommRing : CommRing (sourceRing X p) :=
  ringValuedStalkCommRing X.left.presheaf p.underlying
local instance targetCommRing : CommRing (targetRing X p) :=
  ringValuedStalkCommRing (f4_analytification X).atlas.holSheafRing.obj p

/-- Algebraic module stalks extended along the actual scalar map. -/
def sourceFunctor : X.left.Modules ⥤ ModuleCat (targetRing X p) :=
  sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying ⋙
    ModuleCat.extendScalars (analytificationScalarStalkMap X p)

/-- Stalks of the actual analytified module sheaves. -/
def targetFunctor : X.left.Modules ⥤ ModuleCat (targetRing X p) :=
  analytifyModules X ⋙ sheafModuleStalkFunctor (analyticRing X) p

/-- The actual tensor comparison is natural in the algebraic module sheaf. -/
def comparison : sourceFunctor X p ⟶ targetFunctor X p where
  app M := ConcreteCategory.ofHom (C := ModuleCat (targetRing X p))
    (analytificationStalkBaseChangeMap X M p)
  naturality {M N} a := by
    have he := semilinearStalkBaseChange_naturality (analytificationScalarStalkMap X p)
      (analytificationModuleStalkMap X M p) (analytificationModuleStalkMap X N p)
      (moduleStalkMap a.val p.underlying)
      (moduleStalkMap ((analytifyModules X).map a).val p)
      (analytificationModuleStalkMap_naturality X a p)
    exact congrArg ModuleCat.ofHom he.symm

/-- Algebraic stalk formation and scalar extension preserve small colimits. -/
instance sourceFunctor_preservesColimits : PreservesColimits (sourceFunctor X p) := by
  letI : PreservesColimitsOfSize.{0, 0}
      (sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying) :=
    sheafModuleStalkFunctor_preservesColimits _ _
  letI : (ModuleCat.extendScalars (analytificationScalarStalkMap X p)).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj _).isLeftAdjoint
  unfold sourceFunctor
  infer_instance

/-- Actual module analytification and analytic stalk formation preserve small colimits. -/
instance targetFunctor_preservesColimits : PreservesColimits (targetFunctor X p) := by
  letI : (TopologicalSpace.Opens.map (analyticToZariski X)).IsContinuous
      (Opens.grothendieckTopology X.left)
      (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint X))) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreserving_opens_map (analyticToZariski X))
      (coverPreserving_opens_map (analyticToZariski X))
  letI : (analytifyModules X).IsLeftAdjoint :=
    (SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).isLeftAdjoint
  letI : PreservesColimitsOfSize.{0, 0} (sheafModuleStalkFunctor (analyticRing X) p) :=
    sheafModuleStalkFunctor_preservesColimits _ _
  unfold targetFunctor
  infer_instance

/-- Invertible comparisons on the two presentation terms give one on their actual cokernel. -/
theorem comparison_cokernel_isIso {M N : X.left.Modules} (f : M ⟶ N)
    [IsIso ((comparison X p).app M)] [IsIso ((comparison X p).app N)] :
    IsIso ((comparison X p).app (cokernel f)) := by
  letI (j : WalkingParallelPair) :
      IsIso ((Functor.whiskerLeft (parallelPair f 0) (comparison X p)).app j) := by
    cases j <;> dsimp <;> infer_instance
  letI : IsIso (Functor.whiskerLeft (parallelPair f 0) (comparison X p)) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit (parallelPair f 0) (comparison X p)
    (Cofork.ofπ (cokernel.π f) ((cokernel.condition f).trans zero_comp.symm))
    (cokernelIsCokernel f)

/-- Invertible comparisons on summands give one on their actual coproduct. -/
theorem comparison_coproduct_isIso {ι : Type} (M : ι → X.left.Modules)
    [∀ i, IsIso ((comparison X p).app (M i))] :
    IsIso ((comparison X p).app (∐ M)) := by
  letI (j : Discrete ι) :
      IsIso ((Functor.whiskerLeft (Discrete.functor M) (comparison X p)).app j) :=
    inferInstanceAs (IsIso ((comparison X p).app (M j.as)))
  letI : IsIso (Functor.whiskerLeft (Discrete.functor M) (comparison X p)) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit (Discrete.functor M) (comparison X p)
    (colimit.cocone _) (colimit.isColimit _)

#print axioms comparison_coproduct_isIso
#print axioms comparison_cokernel_isIso
#print axioms sourceFunctor_preservesColimits
#print axioms targetFunctor_preservesColimits
#print axioms sourceFunctor
#print axioms targetFunctor
#print axioms comparison
end HodgeLean.Foundations.LefschetzOneOne.StalkBaseChange
