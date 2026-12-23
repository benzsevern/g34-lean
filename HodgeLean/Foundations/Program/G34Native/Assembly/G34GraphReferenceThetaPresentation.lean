module

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodCubeOverlapDefs
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_projPresentation_pullback_sigma_eq_toProj_eq

/-! # The actual coordinate pullback on the selected G34 graph frame -/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor

local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)

/-- Pull back the coordinate sections and use the graph certificate to fix the base.
Source: G34 v1.5, §2.1 (checked against source), and the FLT (2026) pullback lemma. -/
theorem exists_graphFramePullbackPresentation (m : wtr_Domain 4) :
    let c := graphCubeFrameAt m
    let J := (c.chart.2.2 ⟨m, c.center_mem⟩).choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom
    let O1 := ProjSpace.twistingSheaf ℂ c.n
    let Lgraph := (Scheme.Modules.pullback J).obj O1
    ∃ P : Lgraph.ProjPresentation X[m].hom c.n,
      P.toProj = J ∧
      ∀ i, P.σ i = ((Scheme.Modules.pullbackPushforwardAdjunction J).unit.app O1).app ⊤
        (ProjSpace.twistingCoordinateSection ℂ c.n i) := by
  classical
  let c := graphCubeFrameAt m
  let cert := c.chart.2.2 ⟨m, c.center_mem⟩
  let J := cert.choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom
  have hbase : J ≫ ProjSpace.π ℂ c.n = X[m].hom := by
    dsimp only [J]
    rw [Category.assoc, ProjSpace.projectiveSpaceIso_hom_π]
    exact cert.choose_spec.2.1
  obtain ⟨P, hσ, hP⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq
      J (ProjSpace.twistingSheafPresentation ℂ c.n)
  refine ⟨⟨P.σ, P.toProj, P.toProj_π.trans hbase, P.frame, P.app_ratio_smul⟩, ?_, hσ⟩
  exact hP.trans (Category.comp_id J)

end HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor

#print axioms HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor.exists_graphFramePullbackPresentation
