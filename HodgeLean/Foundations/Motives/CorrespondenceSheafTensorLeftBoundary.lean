module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafLeftBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationSectionDifferential
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalSection

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Tensoring a differential section on the left with a closed section is an actual sheaf tensor differential. -/
theorem additiveSheafTensorGlobalSection_left_boundary (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (a : (I.X p).obj.obj (op ⊤)) (b : (J.X q).obj.obj (op ⊤))
    (hb : (J.d q (q + 1)).hom.app (op ⊤) b = 0) :
    ((additiveSheafTensorComplex Y I J).d (p + q) ((p + 1) + q)).hom.app (op ⊤)
      (additiveSheafTensorGlobalSection Y I J p q a b) =
    additiveSheafTensorGlobalSection Y I J (p + 1) q ((I.d p (p + 1)).hom.app (op ⊤) a) b := by
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  let K := R.obj I
  let L := R.obj J
  let T := additiveTensorPresheafComplex Y K L
  exact (additivePresheafComplexSheafificationUnit_section_differential Y T
    (p + q) ((p + 1) + q) (additiveTensorPresheafGlobalSection Y K L p q a b)).trans
      (congrArg (((additivePresheafComplexSheafificationUnit Y T).f ((p + 1) + q)).app (op ⊤))
        (additiveTensorPresheafGlobalSection_left_boundary Y K L p q a b hb))

end HodgeLean.Foundations.Motives
