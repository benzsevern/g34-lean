module

public import HodgeLean.Foundations.Program.G32Native.RetainedEuclideanMetricFamily
public import HodgeLean.Foundations.Program.G32Native.RetainedEuclideanMetricSection
public import HodgeLean.Foundations.Program.G32Native.RetainedEuclideanNormalFieldData
public import HodgeLean.Foundations.Program.G32Native.RetainedConormalAffineIndependence
public import HodgeLean.Foundations.Program.G32Native.RetainedAnalyticQuotientRegularity

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Bundle
open scoped Manifold ContDiff
open HodgeLean.Foundations.Program HodgeLean.Adapters
namespace HodgeLean.Foundations.TubularEuler
open BundleThom
variable {Q W : Over (Spec ↧ℂ)} [IsIntegral Q.left]
variable [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] [IsSeparated Q.hom]
variable [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
variable (ι : Q ⟶ W) [IsClosedImmersion ι.left] (k : ℕ)
variable {V : Scheme} (v : V ⟶ W.left) [IsOpenImmersion v]
variable (j : Q.left ⟶ V) [IsClosedImmersion j] (hj : j ≫ v = ι.left)
variable [SmoothOfRelativeDimension k Q.hom]
variable [SmoothOfRelativeDimension (k + k) (v ≫ W.hom)]
attribute [local instance] retainedNormalFieldFibreTopology retainedNormalFieldTotalTopology
  retainedNormalFieldLiftClosed retainedNormalFieldAmbientDimension
local notation "X" => Over.mk (v ≫ W.hom)
local notation "J" => i1_smoothLift ι v j hj
local notation "NT" => TotalSpace (Fin k → ℂ) (i1_normalFibre j)
local notation "zN" => zeroSection (Fin k → ℂ) (i1_normalFibre j)


/-- Membership in a normal frame source depends only on the base point. -/
theorem retained_normalFrame_mem_source
    (U : Q.left.Opens)
    (E : (Scheme.Modules.pullback U.ι).obj (Conormal.sheaf j) ≅
      SheafOfModules.free.{0} (R := U.toScheme.ringCatSheaf) (Fin k))
    (p : NT) :
    p ∈ (i1_normalFrameTrivialization j k U E).source ↔
      p.proj ∈ Point.overOpen U := Iff.rfl

#print axioms retained_normalFrame_mem_source
end HodgeLean.Foundations.TubularEuler
