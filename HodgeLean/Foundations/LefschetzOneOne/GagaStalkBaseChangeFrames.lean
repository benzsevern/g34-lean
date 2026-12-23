module

public import HodgeLean.Foundations.LefschetzOneOne.GagaFrameGenerator
public import HodgeLean.Foundations.LefschetzOneOne.GagaStalkBaseChangeLocalIso
public import HodgeLean.Foundations.LefschetzOneOne.GagaStalkBaseChangeUnit
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SheafFrames

@[expose] public section

/-! # The actual tensor stalk comparison for locally framed modules -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne.StalkBaseChange
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : AlgebraicGeometry.ComplexPoint X)
local instance framesSourceCommRing : CommRing (sourceRing X p) := sourceCommRing X p
local instance framesTargetCommRing : CommRing (targetRing X p) := targetCommRing X p

/-- A local frame makes the actual tensor comparison invertible at the specified complex point. -/
theorem comparison_isIso_of_frame {M : X.left.Modules} (U : X.left.Opens)
    (hp : p.underlying ∈ U)
    (e : M.over U ≅ SheafOfModules.unit (X.left.ringCatSheaf.over U)) :
    IsIso ((comparison X p).app M) := by
  let a := openSectionGeneratorMap M U (localFrameSection e)
  let eO : (SheafOfModules.unit X.left.ringCatSheaf).over U ≅
      SheafOfModules.unit (X.left.ringCatSheaf.over U) := Iso.refl _
  let b := openSectionGeneratorMap (SheafOfModules.unit X.left.ringCatSheaf) U
    (localFrameSection eO)
  letI : IsIso (a.over U) := frameGeneratorMap_over_isIso e
  letI : IsIso (b.over U) := frameGeneratorMap_over_isIso eO
  have hO : IsIso ((comparison X p).app (SheafOfModules.unit X.left.ringCatSheaf)) :=
    comparison_unit_isIso X p
  have hK := (comparison_isIso_iff_of_over X p b U hp).mpr hO
  exact (comparison_isIso_iff_of_over X p a U hp).mp hK

/-- The actual tensor stalk comparison is invertible on every algebraic line. -/
theorem comparison_line_isIso (L : Curves.Picard.LineBundles.Line X.left) :
    IsIso ((comparison X p).app L.module) := by
  obtain ⟨U, hp, ⟨e⟩⟩ := L.trivial p.underlying
  exact comparison_isIso_of_frame X p U hp (Curves.Picard.LineBundles.frameOver e)

#print axioms comparison_isIso_of_frame
#print axioms comparison_line_isIso
end HodgeLean.Foundations.LefschetzOneOne.StalkBaseChange
