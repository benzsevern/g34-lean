module

public import HodgeLean.Foundations.Motives.CorrespondencePreferredPointChartHolomorphic
public import HodgeLean.Foundations.Motives.CorrespondenceEtaleFibreContribution
public import HodgeLean.Foundations.Program.SchoenCycleC1EtaleFibreHelpers

@[expose] public section

/-! # Canonical local etale contributions on smooth component neighbourhoods
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular AlgebraicGeometry.SingularCycles HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Finite etale maps on smooth component neighbourhoods carry actual
complex local orientations with coefficient one, including nonproper opens.
Source: Fulton, Intersection Theory, §§1.7 and 19.1; Hatcher, Proposition 2.30. -/
theorem finite_etale_smooth_local_contribution
    (X Y : Over (Spec ↧ℂ))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [Smooth X.hom] [Smooth Y.hom] [IsIntegral Y.left] [T1Space (ComplexPoint X)]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [SmoothOfRelativeDimension n Y.hom]
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] (x : ComplexPoint X)
    (hfinite : ((Point.map f) ⁻¹' {Point.map f x}).Finite) :
    relativeHomologyMap ℚ (2 * n)
      (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap f)) (Point.map f x))
      (finiteSupportContribution (TopCat.of (ComplexPoint X))
        ((Point.map f) ⁻¹' {Point.map f x}) hfinite (2 * n) ⟨x, rfl⟩
        (complexLocalOrientation X n x)) = complexLocalOrientation Y n (Point.map f x) := by
  have hcover := (HodgeLean.Foundations.Program.s2e_c1_finite_etale_analytic_cover X Y f).1
  obtain ⟨U, hU, hxU, hinj⟩ := hcover.isLocalHomeomorph.isLocallyInjective x
  have hisol : ∀ u ∈ U, Point.map f u = Point.map f x → u = x :=
    fun u hu hux => hinj hu hxU hux
  have hxs : x.underlying ∈ (ccm3_inverseIdeal f.left (Point.map f x).underlying).support := by
    rw [ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap]
    change (Point.map f x).underlying ∈ closure ({(Point.map f x).underlying} : Set Y.left)
    exact subset_closure (Set.mem_singleton _)
  let v : (ccm3_inverseIdeal f.left (Point.map f x).underlying).subscheme := ⟨x.underlying, hxs⟩
  have hv : (ccm3_inverseIdeal f.left (Point.map f x).underlying).subschemeι v = x.underlying := rfl
  have hlen : ccm3_genericLength f.left (Point.map f x).underlying v = 1 :=
    (pointFibreLength_eq_genericLength f.left (Point.map f x).underlying v (by rfl)).symm.trans
      (unramified_pointFibreLength_eq_one f.left _)
  have hfin : ccm3_genericLength f.left (Point.map f x).underlying v < ⊤ := by
    rw [hlen]
    exact ENat.coe_lt_top 1
  have hx : x ∈ (pointChart (preferredPointNormalChart X n x)).source := by
    rw [pointChart_preferredPointNormalChart]
    exact mem_localChart_source X n x
  have hy : Point.map f x ∈
      (pointChart (preferredPointNormalChart Y n (Point.map f x))).source := by
    rw [pointChart_preferredPointNormalChart]
    exact mem_localChart_source Y n (Point.map f x)
  have h := finite_etale_fibre_contribution_unit f n x hfinite
    (preferredPointNormalChart X n x) (preferredPointNormalChart Y n (Point.map f x))
    (preferredPointNormalChart_isHolChart X n x)
    (preferredPointNormalChart_isHolChart Y n (Point.map f x)) hx hy U hU hxU hisol v hv hfin
  have hX := preferredPointNormalChart_localClass X n x hx
  have hY := preferredPointNormalChart_localClass Y n (Point.map f x) hy
  exact (congrArg (fun c => relativeHomologyMap ℚ (2 * n)
    (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap f)) (Point.map f x))
    (finiteSupportContribution (TopCat.of (ComplexPoint X))
      ((Point.map f) ⁻¹' {Point.map f x}) hfinite (2 * n) ⟨x, rfl⟩ c)) hX.symm).trans
        (h.trans hY)

end HodgeLean.Foundations.Motives
