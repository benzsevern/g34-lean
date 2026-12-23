module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedCocycle
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedSectionRestriction
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticMatchingSheaf

/-! Actual evaluation of algebraic matching sections in the holomorphic matching module. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluate each regular matching coordinate with the fixed ringed-space map.
Source: Serre, GAGA, §2, analytification of locally free sheaves. -/
def evaluatedMatchingSection (c : Curves.Picard.LineBundles.Cocycle X.left)
    (U : X.left.Opens) (s : Curves.Picard.LineBundles.Matching c U) :
    Matching (analytifiedCocycle X c) ((TopologicalSpace.Opens.map (analyticToZariski X)).obj U) where
  value i := (analytificationRingMap X).hom.app (Opposite.op (U ⊓ c.opens i)) (s.value i)
  compatible i j := by
    let W := U ⊓ c.opens i ⊓ c.opens j
    have hjW : W ≤ U ⊓ c.opens j :=
      le_inf (inf_le_left.trans inf_le_left) inf_le_right
    refine (analytifySection_restrict X hjW (s.value j)).symm.trans ?_
    refine (congrArg (fun a : Γ(X.left, W) =>
      (analytificationRingMap X).hom.app (Opposite.op W) a) (s.compatible i j)).trans ?_
    refine (((analytificationRingMap X).hom.app (Opposite.op W)).hom.map_mul _ _).trans ?_
    exact congrArg₂ (· * ·)
      (analytifiedTransition_source_value X c i j W
        (inf_le_left.trans inf_le_right) inf_le_right).symm
      (analytifySection_restrict X inf_le_left (s.value i))

/-- Evaluation of matching coordinates preserves addition of actual sections.
Source: Serre, GAGA, §2, the morphism of structure sheaves. -/
theorem evaluatedMatchingSection_add (c : Curves.Picard.LineBundles.Cocycle X.left)
    (U : X.left.Opens) (s t : Curves.Picard.LineBundles.Matching c U) :
    evaluatedMatchingSection X c U (s + t) =
      evaluatedMatchingSection X c U s + evaluatedMatchingSection X c U t := by
  apply Matching.ext
  intro i
  change (analytificationRingMap X).hom.app (Opposite.op (U ⊓ c.opens i))
      (s.value i + t.value i) = _
  exact ((analytificationRingMap X).hom.app (Opposite.op (U ⊓ c.opens i))).hom.map_add _ _

/-- Scalar multiplication of actual matching sections is transported by the prescribed structure-sheaf map.
Source: Serre, GAGA, §2, the morphism of structure sheaves. -/
theorem evaluatedMatchingSection_smul (c : Curves.Picard.LineBundles.Cocycle X.left)
    (U : X.left.Opens) (a : Γ(X.left, U)) (s : Curves.Picard.LineBundles.Matching c U) :
    evaluatedMatchingSection X c U (a • s) =
      analytifySectionHom X U a • evaluatedMatchingSection X c U s := by
  apply Matching.ext
  intro i
  let W := U ⊓ c.opens i
  have hWU : W ≤ U := inf_le_left
  change analytifySectionHom X W
      (X.left.presheaf.map (homOfLE hWU).op a * s.value i) =
    (analyticRing X).obj.map
      ((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE hWU)).op
      (analytifySectionHom X U a) * analytifySectionHom X W (s.value i)
  exact ((analytifySectionHom X W).map_mul _ _).trans
    (congrArg (fun b : Section X ((TopologicalSpace.Opens.map (analyticToZariski X)).obj W) =>
      b * analytifySectionHom X W (s.value i)) (analytifySection_restrict X hWU a))

/-- Evaluation of actual matching sections commutes with restriction of their algebraic open.
Source: Serre, GAGA, §2, naturality of the morphism of structure sheaves. -/
theorem evaluatedMatchingSection_restrict (c : Curves.Picard.LineBundles.Cocycle X.left)
    {U V : X.left.Opens} (h : V ≤ U) (s : Curves.Picard.LineBundles.Matching c U) :
    evaluatedMatchingSection X c V (Curves.Picard.LineBundles.Matching.restrict h s) =
      Matching.restrict
        (((TopologicalSpace.Opens.map (analyticToZariski X)).map (homOfLE h)).le)
        (evaluatedMatchingSection X c U s) := by
  apply Matching.ext
  intro i
  exact analytifySection_restrict X (inf_le_inf_right (c.opens i) h) (s.value i)

#print axioms evaluatedMatchingSection_restrict
#print axioms evaluatedMatchingSection_smul
#print axioms evaluatedMatchingSection_add
#print axioms evaluatedMatchingSection
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
