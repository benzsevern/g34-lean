module

public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifyTensorLocal
public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedLocalDetection

@[expose] public section

/-! # Actual tensor analytification of arbitrary algebraic lines -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The specified tensor comparison is invertible for every pair of algebraic lines. -/
theorem analytifyTensorHom_line_isIso (M N : Line X.left) :
    IsIso (analytifyTensorHom X M.module N.module) := by
  apply sheafModuleMap_isIso_of_over_cover
  intro p
  obtain ⟨U, hpU, ⟨e⟩⟩ := M.trivial p.underlying
  obtain ⟨V, hpV, ⟨g⟩⟩ := N.trivial p.underlying
  let W := U ⊓ V
  let eW := restrictOverFrame (frameOver e) (inf_le_left : W ≤ U)
  let gW := restrictOverFrame (frameOver g) (inf_le_right : W ≤ V)
  exact ⟨(Opens.map (analyticToZariski X)).obj W, ⟨hpU,hpV⟩,
    analytifyTensorHom_over_isIso_of_frames X W eW gW⟩

/-- The actual pullback tensor isomorphism retains the canonical tensor comparison as its forward map. -/
def analytifyTensorIso (M N : Line X.left) :
    (analytifyModules X).obj (tensor M.module N.module) ≅
      analyticTensor X ((analytifyModules X).obj M.module) ((analytifyModules X).obj N.module) :=
  letI := analytifyTensorHom_line_isIso X M N
  asIso (analytifyTensorHom X M.module N.module)

#print axioms analytifyTensorHom_line_isIso
#print axioms analytifyTensorIso
end HodgeLean.Foundations.LefschetzOneOne
