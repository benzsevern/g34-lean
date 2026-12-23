module

public import HodgeLean.Foundations.Library.Analytic.GAGALineGlobalSections
import HodgeLean.Foundations.LefschetzOneOne.GagaHomSectionLifting
import HodgeLean.Foundations.LefschetzOneOne.GagaLineIsoReflection

/-! # Descent of the specified isomorphism between analytified lines -/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne

namespace HodgeLean.Foundations.Library.Analytic

/-- Degree zero on the tensor-dual Hom line lifts the specified analytic isomorphism and
identifies the algebraic inverse with the analytic inverse.
Source: Serre, *Géométrie algébrique et géométrie analytique* (1956), §3, no. 12, Thm. 2
(checked against source). -/
theorem exists_algebraicLineIso_of_analyticIso (hGAGA : GAGALineGlobalSectionSurjectivity)
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (M N : Line X.left)
    (e : (analytifyModules X).obj M.module ≅ (analytifyModules X).obj N.module) :
    ∃ f : M.module ≅ N.module, (analytifyModules X).mapIso f = e := by
  obtain ⟨f, hf⟩ := lineMap_lift_from_actual_homSections X M N
    (hGAGA X (algebraicHomLine M N)) e.hom
  change (analytifyModules X).map f = e.hom at hf
  let _ : IsIso ((analytifyModules X).map f) := by
    rw [hf]
    infer_instance
  let _ : IsIso f := algebraic_line_map_isIso_of_analytic X M N f
  exact ⟨asIso f, Iso.ext hf⟩

end HodgeLean.Foundations.Library.Analytic

#print axioms HodgeLean.Foundations.Library.Analytic.exists_algebraicLineIso_of_analyticIso
