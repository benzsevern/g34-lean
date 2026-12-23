module

public import HodgeLean.Foundations.Motives.CorrespondenceComplexAdjunct
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonSectionTransport

@[expose] public section

/-! # Global sections of the actual inverse-image adjunct
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Pulling sections through the unit and then the adjunct equals the original pushforward section map. -/
theorem globalSections_sheafComplexPullbackAdjunct {X Y : TopCat.{0}} (q : X ⟶ Y)
    {K : CochainComplex (TopCat.Sheaf AddCommGrpCat Y) ℤ}
    {L : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℤ}
    (u : K ⟶ ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex (.up ℤ)).obj L) :
    HodgeLean.Topology.RationalSheafComparison.globalInverseImageComplexUnit q K ≫
        ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
          (.up ℤ)).map (sheafComplexPullbackAdjunct q u) =
      ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
        (.up ℤ)).map u := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply AddCommGrpCat.hom_ext
  ext x
  have h := ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv
    (K.X n) (L.X n)).apply_symm_apply (u.f n)
  change (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).unit.app (K.X n) ≫
    (TopCat.Sheaf.pushforward AddCommGrpCat q).map
      (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv
        (K.X n) (L.X n)).symm (u.f n)) = u.f n at h
  exact congrArg (fun k => k.hom.app (op ⊤) x) h

end HodgeLean.Foundations.Motives
