module

public import HodgeLean.Foundations.LefschetzOneOne.GagaPresentationTools
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

/-! # Reductions for the fixed module analytification

The generator maps and component comparisons must be supplied by geometry.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Componentwise injectivity suffices for the actual finite algebraic line sums. -/
theorem lineSumMapInjective (P Q : GagaLineSum X.left)
    (h : ∀ i j, Function.Injective
      (fun f : (P.line i).module ⟶ (Q.line j).module ↦ (analytifyModules X).map f)) :
    Function.Injective (fun f : P.module ⟶ Q.module ↦ (analytifyModules X).map f) := by
  apply PresentationTools.map_injective_from_summands
    (analytifyModules X) (fun i ↦ (P.line i).module)
  intro i
  letI : HasBiproduct (fun j ↦ (Q.line j).module) := HasBiproduct.of_hasCoproduct _
  exact PresentationTools.map_injective_into_finite_sum
    (analytifyModules X) (fun j ↦ (Q.line j).module) (h i)

/-- The two actual generator epimorphisms determine the analytic cokernel comparison. -/
def analyticPresentationFromGenerators (P Q : GagaLineSum X.left) (L : AnalyticLine X)
    (q : (analytifyModules X).obj Q.module ⟶ L.module) [Epi q]
    (r : (analytifyModules X).obj P.module ⟶ kernel q) [Epi r] :
    cokernel (r ≫ kernel.ι q) ≅ L.module :=
  PresentationTools.presentationIso q r

/-- The comparison uses the chosen generator map without a change of scalar. -/
theorem analyticPresentationFromGenerators_projection (P Q : GagaLineSum X.left)
    (L : AnalyticLine X) (q : (analytifyModules X).obj Q.module ⟶ L.module) [Epi q]
    (r : (analytifyModules X).obj P.module ⟶ kernel q) [Epi r] :
    cokernel.π (r ≫ kernel.ι q) ≫
      (analyticPresentationFromGenerators X P Q L q r).hom = q :=
  PresentationTools.presentationIso_projection q r

#print axioms lineSumMapInjective
#print axioms analyticPresentationFromGenerators
#print axioms analyticPresentationFromGenerators_projection
end HodgeLean.Foundations.LefschetzOneOne
