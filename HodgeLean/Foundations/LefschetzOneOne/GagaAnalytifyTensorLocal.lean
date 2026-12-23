module

public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifyTensor
public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorLocalIso
public import HodgeLean.Foundations.LefschetzOneOne.GagaPullbackLocalIso
public import HodgeLean.Foundations.LefschetzOneOne.GagaFrameGenerator
public import HodgeLean.Foundations.LefschetzOneOne.GagaPresentationLocalFrames

@[expose] public section

/-! # Local invertibility of the actual analytification tensor comparison -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- A pair of neighbourhood isomorphisms transports local invertibility of the specified tensor comparison. -/
theorem analytifyTensorHom_over_isIso_iff {M M' N N' : X.left.Modules}
    (a : M ⟶ M') (b : N ⟶ N') (U : X.left.Opens)
    [IsIso (a.over U)] [IsIso (b.over U)] :
    IsIso ((analytifyTensorHom X M N).over ((Opens.map (analyticToZariski X)).obj U)) ↔
      IsIso ((analytifyTensorHom X M' N').over ((Opens.map (analyticToZariski X)).obj U)) := by
  let V := (Opens.map (analyticToZariski X)).obj U
  let F := analytifyModules X
  let G := SheafOfModules.overFunctor (analyticRing X) V
  haveI : IsIso ((tensorMap a b).over U) :=
    RingedTensor.map_over_isIso (R := X.left.sheaf) a b U
  haveI : IsIso ((F.map (tensorMap a b)).over V) := analytification_over_isIso X (tensorMap a b) U
  haveI : IsIso ((F.map a).over V) := analytification_over_isIso X a U
  haveI : IsIso ((F.map b).over V) := analytification_over_isIso X b U
  haveI : IsIso ((RingedTensor.map (F.map a) (F.map b)).over V) :=
    RingedTensor.map_over_isIso (R := analyticCommRing X) (F.map a) (F.map b) V
  apply (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk (asIso (G.map (F.map (tensorMap a b))))
      (asIso (G.map (RingedTensor.map (F.map a) (F.map b)))) ?_)
  change G.map (F.map (tensorMap a b)) ≫ G.map (analytifyTensorHom X M' N') =
    G.map (analytifyTensorHom X M N) ≫ G.map (RingedTensor.map (F.map a) (F.map b))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact G.congr_map (analytifyTensorHom_naturality X a b)

/-- Two algebraic frames give local invertibility without requiring global algebraic frames. -/
theorem analytifyTensorHom_over_isIso_of_frames {M N : X.left.Modules}
    (U : X.left.Opens)
    (e : M.over U ≅ SheafOfModules.unit (X.left.ringCatSheaf.over U))
    (g : N.over U ≅ SheafOfModules.unit (X.left.ringCatSheaf.over U)) :
    IsIso ((analytifyTensorHom X M N).over ((Opens.map (analyticToZariski X)).obj U)) := by
  let a := openSectionGeneratorMap M U (localFrameSection e)
  let b := openSectionGeneratorMap N U (localFrameSection g)
  let eO : (SheafOfModules.unit X.left.ringCatSheaf).over U ≅
      SheafOfModules.unit (X.left.ringCatSheaf.over U) := Iso.refl _
  let c := openSectionGeneratorMap (SheafOfModules.unit X.left.ringCatSheaf) U
    (localFrameSection eO)
  haveI : IsIso (a.over U) := frameGeneratorMap_over_isIso e
  haveI : IsIso (b.over U) := frameGeneratorMap_over_isIso g
  haveI : IsIso (c.over U) := frameGeneratorMap_over_isIso eO
  haveI : IsIso (analytifyTensorHom X (unit X.left) (unit X.left)) :=
    analytifyTensorHom_isIso_of_frames X (Iso.refl _) (Iso.refl _)
  have hO : IsIso ((analytifyTensorHom X (unit X.left) (unit X.left)).over
      ((Opens.map (analyticToZariski X)).obj U)) :=
    inferInstanceAs (IsIso ((SheafOfModules.overFunctor (analyticRing X)
      ((Opens.map (analyticToZariski X)).obj U)).map
        (analytifyTensorHom X (unit X.left) (unit X.left))))
  have hK := (analytifyTensorHom_over_isIso_iff X c c U).mpr hO
  exact (analytifyTensorHom_over_isIso_iff X a b U).mp hK

#print axioms analytifyTensorHom_over_isIso_iff
#print axioms analytifyTensorHom_over_isIso_of_frames
end HodgeLean.Foundations.LefschetzOneOne
