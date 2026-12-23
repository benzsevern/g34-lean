module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalSection
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafGlobalSectionClosed
public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationSectionClosed

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- A tensor of closed actual global sections is closed in the actual sheaf tensor complex. -/
theorem additiveSheafTensorGlobalSection_closed (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (a : (I.X p).obj.obj (op ⊤)) (b : (J.X q).obj.obj (op ⊤))
    (ha : (I.d p (p + 1)).hom.app (op ⊤) a = 0)
    (hb : (J.d q (q + 1)).hom.app (op ⊤) b = 0) :
    ((additiveSheafTensorComplex Y I J).d (p + q) (p + q + 1)).hom.app (op ⊤)
      (additiveSheafTensorGlobalSection Y I J p q a b) = 0 := by
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  exact additivePresheafComplexSheafificationUnit_section_closed Y
    (additiveTensorPresheafComplex Y (R.obj I) (R.obj J)) (p + q)
    (additiveTensorPresheafGlobalSection Y (R.obj I) (R.obj J) p q a b)
    (additiveTensorPresheafGlobalSection_closed Y (R.obj I) (R.obj J) p q a b ha hb)

end HodgeLean.Foundations.Motives
