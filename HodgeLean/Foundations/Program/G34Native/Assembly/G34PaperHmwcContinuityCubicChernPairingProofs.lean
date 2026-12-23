module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison
import HodgeLean.Foundations.Library.Families.ThetaReferencePresentation
import HodgeLean.Foundations.Program.G34Native.Assembly.G34GraphMarkedThetaModel
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB2B4
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts

/-! # The Chern pairing of the graph cubic line

Implication from the marked cubic theta model of each graph fibre and the factor-coordinate
Chern evaluation. -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Papers HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityCubicChernPairingProofs

open BoundaryPeriodTorus G34PaperHmwcContinuity

-- Unfolding `graphChernPairing` against the marked pairing needs the deeper recursion limit,
-- as in `G34PaperHmwcB1ChartChecks.pairing_eq_chart_coefficient`.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- B2. The selected hyperplane pullback has three times the graph Riemann form on the ordered
graph periods.
Source: G34 v1.5, §2 `def:weiltype`, TeX 139–141 and §2.1 `subsec:moduli`, TeX 149–150, for the
polarization, and §6, proof of `thm:transfer`, TeX line 371, for the marked fibres; the factor 3
is the tensor cube of the graph presentation. -/
theorem graphCubicLine_chernPairing : CubicChernPairing := by
  intro m l v
  let X := (boundary_g34_universalFamily.univ m).X
  let c := graphCubeFrameAt m
  let w : c.domain := ⟨m, c.center_mem⟩
  let J := (c.chart.2.2 w).choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom
  have hbase : J ≫ ProjSpace.π ℂ c.n = X.hom := by
    change ((c.chart.2.2 w).choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom) ≫
      ProjSpace.π ℂ c.n = X.hom
    rw [Category.assoc, ProjSpace.projectiveSpaceIso_hom_π]
    exact (c.chart.2.2 w).choose_spec.2.1
  obtain ⟨P₀, _, hP₀⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq
      J (ProjSpace.twistingSheafPresentation ℂ c.n)
  have hP₀' : P₀.toProj = J := hP₀.trans (Category.comp_id _)
  obtain ⟨P, hP⟩ : ∃ P : (graphCubicLine m).module.ProjPresentation X.hom c.n, P.toProj = J :=
    ⟨⟨P₀.σ, P₀.toProj, P₀.toProj_π.trans hbase, P₀.frame, P₀.app_ratio_smul⟩, hP₀'⟩
  obtain ⟨u, ν, t, Q, hQ, e, b, _, _, hQν, hshift, hcover, he, _, hmap⟩ :=
    G34GraphMarkedThetaModel.exists_graphMarkedThetaModel m
  have hR : Nonempty (ReferenceFactorCoordinates X u Q 0 b P) :=
    referenceFactorCoordinates_of_thetaPresentation X u Q hQ 0 e b P he (hP.trans hmap)
  obtain ⟨R⟩ := hR
  let marking := weilPeriodIntegralMarking 3 1 (by norm_num) boundary_g34_universalFamily.univ
    boundary_g34_universalFamily_fibres m
  let κ : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ) := marking.symm.trans ν.toAddEquiv
  have hκ (k : weil_period_Lattice (Fin 4 ⊕ Fin 4)) : κ (marking k) = ν k :=
    congrArg ν (marking.symm_apply_apply k)
  have hloop : ∀ (k : abelianPeriodLattice X) (r : ℝ),
      u.cover ((r : ℂ) • b5_lattice (Fin u.rank → ℤ) u.filtration (κ k)) =
        abelianLatticeLoop X k (r : UnitAddCircle) := by
    intro k r
    obtain ⟨k', rfl⟩ := marking.surjective k
    have ht : t (graphPeriodShift m k') = b5_lattice _ u.filtration (ν k') := by
      simpa only [zero_add, map_zero] using hshift 0 k'
    rw [hκ, ← ht, ← map_smul, hcover]
    exact graphPeriodPoint_eq_abelianLatticeLoop m r k'
  have h : bh4_periodPair X (marking l) (marking v)
      (rationalChernClass X (framePicardMap X (analyticLineClass X
        (AnalyticPullback.analytifiedLine X (graphCubicLine m))))) =
      3 * (Q (κ (marking l)) (κ (marking v)) : ℚ) :=
    chernPairing_of_cubicFactorCoordinates X (graphCubicLine m) u Q hQ κ hloop
      R.coordinates (marking l) (marking v)
  rw [hκ, hκ, hQν] at h
  unfold graphChernPairing
  exact h

#print axioms graphCubicLine_chernPairing

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityCubicChernPairingProofs
