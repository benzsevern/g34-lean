module

public import HodgeLean.Foundations.LefschetzOneOne.GagaStalkBaseChangeFunctor
public import HodgeLean.Foundations.LefschetzOneOne.GagaPullbackLocalIso

@[expose] public section

/-! # Local isomorphisms transport invertibility of the actual stalk tensor comparison -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne.StalkBaseChange
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : AlgebraicGeometry.ComplexPoint X)
local instance localIsoSourceCommRing : CommRing (sourceRing X p) := sourceCommRing X p
local instance localIsoTargetCommRing : CommRing (targetRing X p) := targetCommRing X p

/-- A neighbourhood isomorphism transports invertibility of the actual tensor comparison. -/
theorem comparison_isIso_iff_of_over {M N : X.left.Modules} (f : M ⟶ N)
    (U : X.left.Opens) (hp : p.underlying ∈ U) [IsIso (f.over U)] :
    IsIso ((comparison X p).app M) ↔ IsIso ((comparison X p).app N) := by
  letI : IsIso ((sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).map f) :=
    sheafModuleStalkMap_isIso_of_over hp f
  letI : IsIso ((sourceFunctor X p).map f) :=
    inferInstanceAs (IsIso ((ModuleCat.extendScalars (analytificationScalarStalkMap X p)).map
      ((sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).map f)))
  letI : IsIso ((targetFunctor X p).map f) :=
    analytification_stalkMap_isIso_of_over X f U p hp
  exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk (asIso ((sourceFunctor X p).map f))
      (asIso ((targetFunctor X p).map f)) (by
        change (sourceFunctor X p).map f ≫ (comparison X p).app N =
          (comparison X p).app M ≫ (targetFunctor X p).map f
        exact (comparison X p).naturality f))

#print axioms comparison_isIso_iff_of_over
end HodgeLean.Foundations.LefschetzOneOne.StalkBaseChange
