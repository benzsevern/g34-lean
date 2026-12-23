module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamTensorPresheafComplex
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

/-! # Sheafification of the actual total tensor complex
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual total tensor complex, sheafified in each degree. -/
def holomorphicDeRhamTensorSheafComplex (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] :
    CochainComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) ℕ :=
  let F := presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
    AddCommGrpCat
  let K := holomorphicDeRhamTensorPresheafComplex X d
  CochainComplex.of (fun n => F.obj (K.X n)) (fun n => F.map (K.d n (n + 1)))
    (fun n => by
      rw [← F.map_comp, K.d_comp_d, F.map_zero])

end HodgeLean.Foundations.Motives
