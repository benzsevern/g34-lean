module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLineInjectivity
public import HodgeLean.Foundations.LefschetzOneOne.GagaGlobalSectionMorphisms
public import HodgeLean.Foundations.LefschetzOneOne.ModuleTransport

@[expose] public section

/-! # The actual global module-section comparison under analytification -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Pull back the actual section morphism and normalize its source by the fixed unit comparison. -/
def analytifyGlobalSection (M : X.left.Modules) (s : Γ(M, ⊤)) :
    ((analytifyModules X).obj M).val.obj (op ⊤) :=
  globalSectionMorphEquiv (analyticRing X) ((analytifyModules X).obj M)
    ((trivialAnalyticComparison X).inv ≫ (analytifyModules X).map
      (globalSectionMorph X.left.ringCatSheaf M s))

/-- The normalized actual global section comparison is natural in the original module arrow. -/
theorem analytifyGlobalSection_naturality {M N : X.left.Modules} (f : M ⟶ N) (s : Γ(M, ⊤)) :
    analytifyGlobalSection X N (f.val.app (op ⊤) s) =
      ((analytifyModules X).map f).val.app (op ⊤) (analytifyGlobalSection X M s) := by
  have h : (trivialAnalyticComparison X).inv ≫ (analytifyModules X).map
      (globalSectionMorph X.left.ringCatSheaf N (f.val.app (op ⊤) s)) =
      ((trivialAnalyticComparison X).inv ≫ (analytifyModules X).map
        (globalSectionMorph X.left.ringCatSheaf M s)) ≫ (analytifyModules X).map f := by
    rw [← globalSectionMorph_comp, Functor.map_comp, Category.assoc]
  exact congrArg (fun a : SheafOfModules.unit (analyticRing X) ⟶ (analytifyModules X).obj N ↦
    a.val.app (op ⊤) (1 : (analyticRing X).obj.obj (op ⊤))) h

/-- The actual normalized global-section comparison is injective for every algebraic line. -/
theorem analytifyGlobalSection_line_injective (L : Curves.Picard.LineBundles.Line X.left) :
    Function.Injective (analytifyGlobalSection X L.module) := by
  intro s t h
  have he := (globalSectionMorphEquiv (analyticRing X)
    ((analytifyModules X).obj L.module)).injective h
  have hf := (cancel_epi (trivialAnalyticComparison X).inv).mp he
  have hg := analytify_line_map_injective X (Curves.Picard.LineBundles.trivialLine X.left) L hf
  exact (globalSectionMorphEquiv X.left.ringCatSheaf L.module).symm.injective hg

#print axioms analytifyGlobalSection_line_injective

#print axioms analytifyGlobalSection
#print axioms analytifyGlobalSection_naturality
end HodgeLean.Foundations.LefschetzOneOne
