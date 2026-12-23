module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafRightBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationSectionDifferential
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalSection

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Tensoring a closed section with a differential section on the right gives a signed actual sheaf tensor differential. -/
theorem additiveSheafTensorGlobalSection_right_boundary (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (a : (I.X p).obj.obj (op ⊤)) (b : (J.X q).obj.obj (op ⊤))
    (ha : (I.d p (p + 1)).hom.app (op ⊤) a = 0) :
    ((additiveSheafTensorComplex Y I J).d (p + q) (p + (q + 1))).hom.app (op ⊤)
      (additiveSheafTensorGlobalSection Y I J p q a b) =
    ((-1 : ℤˣ) ^ p) • additiveSheafTensorGlobalSection Y I J p (q + 1) a
      ((J.d q (q + 1)).hom.app (op ⊤) b) := by
  let R := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  let K := R.obj I
  let L := R.obj J
  let T := additiveTensorPresheafComplex Y K L
  let u := ((additivePresheafComplexSheafificationUnit Y T).f (p + (q + 1))).app (op ⊤)
  have h := additivePresheafComplexSheafificationUnit_section_differential Y T
    (p + q) (p + (q + 1)) (additiveTensorPresheafGlobalSection Y K L p q a b)
  rw [additiveTensorPresheafGlobalSection_right_boundary Y K L p q a b ha] at h
  refine h.trans ?_
  change u (((-1 : ℤˣ) ^ p) • additiveTensorPresheafGlobalSection Y K L p (q + 1) a
      ((J.d q (q + 1)).hom.app (op ⊤) b)) =
    ((-1 : ℤˣ) ^ p) • u (additiveTensorPresheafGlobalSection Y K L p (q + 1) a
      ((J.d q (q + 1)).hom.app (op ⊤) b))
  simp only [Units.smul_def]
  exact map_zsmul u.hom _ _

end HodgeLean.Foundations.Motives
