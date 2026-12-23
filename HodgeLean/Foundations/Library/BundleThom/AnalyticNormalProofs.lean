module

public import HodgeLean.Foundations.Library.BundleThom.AnalyticNormalDefs
public import HodgeLean.Foundations.Library.BundleThom.NormalAtlasConstructionHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2SmoothConormalFramesHelpers

@[expose] public section

/-! # Analytification of the normal bundle

The topologies are fixed by local algebraic evaluation, before the bundle
existence obligation is stated. No characteristic class belongs to the data. -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Bundle
namespace HodgeLean.Foundations.BundleThom

variable {Q : Over (Spec ↧ℂ)} {V : Scheme} (j : Q.left ⟶ V) (k : ℕ)

/-- Bundle atlas on the actual dual fibres with their algebraic evaluation topology.
Source: Hartshorne, Algebraic Geometry, II.5 and II.8; Bott–Tu, §6. -/
structure I1AnalyticNormal where
  /-- Local product charts for the fixed total topology. -/
  fiberBundle : FiberBundle (Fin k → ℂ) (i1_normalFibre j)
  /-- The same charts have complex linear transitions. -/
  vectorBundle : letI := fiberBundle; VectorBundle ℂ (Fin k → ℂ) (i1_normalFibre j)

/-- Analytification of the dual of the smooth immersion's conormal sheaf.
Source: Hartshorne, Algebraic Geometry, II.8; Bott–Tu, §6, complex bundles. -/
theorem i1_analyticNormal_exists_aux
    (sV : V ⟶ Spec ↧ℂ) (hj : j ≫ sV = Q.hom)
    [IsClosedImmersion j] [SmoothOfRelativeDimension k Q.hom]
    [SmoothOfRelativeDimension (k + k) sV] : Nonempty (I1AnalyticNormal j k) := by
  let frames := i1_smoothConormalFrameAt j k sV hj
  exact ⟨⟨i1_normalFiberBundle j k frames, i1_normalVectorBundle j k frames⟩⟩

example (N : I1AnalyticNormal j k) :
    FiberBundle (Fin k → ℂ) (i1_normalFibre j) := N.fiberBundle

end HodgeLean.Foundations.BundleThom
