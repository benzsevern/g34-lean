module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Transport
public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorUnit
public import HodgeLean.Foundations.LefschetzOneOne.ModuleDefs

@[expose] public section

/-! # The specified tensor comparison for actual module analytification -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The commutative ring sheaf underlying the actual analytic module category. -/
abbrev analyticCommRing := (HodgeLean.Foundations.Analytic.f4_analytification X).atlas.holSheafRing

local instance tensorComparisonContinuous : (Opens.map (analyticToZariski X)).IsContinuous
    (Opens.grothendieckTopology X.left)
    (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map (analyticToZariski X))
    (coverPreserving_opens_map (analyticToZariski X))

local instance tensorComparisonFinal : (Opens.map (analyticToZariski X)).Final := by
  constructor
  intro U
  let t : StructuredArrow U (Opens.map (analyticToZariski X)) :=
    .mk (Y := ⊤) (homOfLE le_top)
  have ht : IsTerminal t :=
    { lift := fun P ↦ StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)
      uniq := by intros; apply StructuredArrow.hom_ext; apply Subsingleton.elim }
  exact isConnected_of_isTerminal _ ht

/-- The actual analytic tensor sheaf, with sheafification retained. -/
abbrev analyticTensor (M N : SheafOfModules (analyticRing X)) : SheafOfModules (analyticRing X) :=
  RingedTensor.tensor (analyticCommRing X) M N

/-- The canonical actual tensor comparison for the fixed analytification functor. -/
def analytifyTensorHom (M N : X.left.Modules) :
    (analytifyModules X).obj (tensor M N) ⟶
      analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N) :=
  RingedTensor.pullbackTensorHom (A := X.left.sheaf) (B := analyticCommRing X)
    (analyticToZariski X) (analytificationRingMap X) M N

/-- The analytification tensor comparison retains both original algebraic module arrows. -/
theorem analytifyTensorHom_naturality {M M' N N' : X.left.Modules}
    (a : M ⟶ M') (b : N ⟶ N') :
    (analytifyModules X).map (tensorMap a b) ≫ analytifyTensorHom X M' N' =
      analytifyTensorHom X M N ≫
        RingedTensor.map ((analytifyModules X).map a) ((analytifyModules X).map b) :=
  RingedTensor.pullbackTensorHom_naturality (A := X.left.sheaf) (B := analyticCommRing X)
    (analyticToZariski X) (analytificationRingMap X) a b

/-- The specified tensor comparison is invertible for modules with specified global algebraic frames. -/
theorem analytifyTensorHom_isIso_of_frames {M N : X.left.Modules}
    (e : M ≅ unit X.left) (g : N ≅ unit X.left) : IsIso (analytifyTensorHom X M N) :=
  RingedTensor.pullbackTensorHom_isIso_of_frames (A := X.left.sheaf) (B := analyticCommRing X)
    (analyticToZariski X) (analytificationRingMap X) e g

#print axioms analyticCommRing
#print axioms analyticTensor
#print axioms analytifyTensorHom
#print axioms analytifyTensorHom_naturality
#print axioms analytifyTensorHom_isIso_of_frames
end HodgeLean.Foundations.LefschetzOneOne
