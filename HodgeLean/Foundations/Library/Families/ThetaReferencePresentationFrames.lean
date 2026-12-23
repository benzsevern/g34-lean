module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleSections
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
import HodgeLean.Foundations.LefschetzOneOne.GagaPullbackLocalIso
import HodgeLean.Foundations.LefschetzOneOne.GagaUnitSectionRestriction
import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifyGlobalSections

/-! # The analytic frames of the actual coordinate sections -/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.LefschetzOneOne

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaReferencePresentationFrames

/-- On a subordinate analytic open, multiplying by the analytified chart
generator is a bijection from holomorphic scalars to analytic sections.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1
(checked against source), with analytification of the local generator by
`analytification_over_isIso`. -/
theorem analytifyGlobalSection_chart_smul_bijective
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {M : X.left.Modules} {n : ℕ} (P : M.ProjPresentation X.hom n) (i : Fin (n + 1))
    (V : Opens (ComplexPoint X))
    (hV : V ≤ ThetaAmpleComparison.complexPointOpen X
      (P.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.X i))) :
    Function.Bijective (fun r : (analyticRing X).obj.obj (op V) ↦
      r • ((analytifyModules X).obj M).val.map (homOfLE (le_top : V ≤ ⊤)).op
        (analytifyGlobalSection X M (P.σ i))) := by
  let W := P.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
    (MvPolynomial.X i)
  let A := ThetaAmpleComparison.complexPointOpen X W
  let f := globalSectionMorph X.left.ringCatSheaf M (P.σ i)
  have hf : IsIso (f.over W) := by
    rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf (X.left.ringCatSheaf.over W)),
      ← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _), NatTrans.isIso_iff_isIso_app]
    intro T
    rw [ConcreteCategory.isIso_iff_bijective]
    exact P.frame i T.unop.left T.unop.hom.le
  let g := (trivialAnalyticComparison X).inv ≫ (analytifyModules X).map f
  let F := SheafOfModules.overFunctor (analyticRing X) A
  let chartMap := F.map ((analytifyModules X).map f)
  have hChartMap : IsIso chartMap := by
    change IsIso (((analytifyModules X).map f).over (ThetaAmpleComparison.complexPointOpen X W))
    exact @analytification_over_isIso X _ _ _ _ _ f W hf
  let chartIso := F.mapIso (trivialAnalyticComparison X).symm ≪≫
    @asIso _ _ _ _ chartMap hChartMap
  have hhom : chartIso.hom = g.over A := by
    change F.map (trivialAnalyticComparison X).inv ≫ chartMap = F.map g
    exact (F.map_comp (trivialAnalyticComparison X).inv ((analytifyModules X).map f)).symm
  let E := localSheafIsoCoordinate chartIso V hV
  have hE (r : (analyticRing X).obj.obj (op V)) :
      E r = r • ((analytifyModules X).obj M).val.map (homOfLE (le_top : V ≤ ⊤)).op
        (analytifyGlobalSection X M (P.σ i)) := by
    change chartIso.hom.val.app (op (Over.mk (homOfLE hV))) r = _
    rw [hhom]
    change g.val.app (op V) r = _
    calc
      _ = g.val.app (op V) (r • (1 : (analyticRing X).obj.obj (op V))) := by
        rw [smul_eq_mul, mul_one]
      _ = r • g.val.app (op V) (1 : (analyticRing X).obj.obj (op V)) :=
        (g.val.app (op V)).hom.map_smul r _
      _ = _ := congrArg (r • ·) (unitSectionHom_generator_restrict g ⊤ V le_top)
  rw [← funext hE]
  exact E.bijective

end HodgeLean.Foundations.Library.Families.ThetaReferencePresentationFrames

#print axioms HodgeLean.Foundations.Library.Families.ThetaReferencePresentationFrames.analytifyGlobalSection_chart_smul_bijective
