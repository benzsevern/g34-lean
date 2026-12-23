module

public import HodgeLean.Foundations.Motives.CorrespondencePreferredPointChartHolomorphic
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatFibreContribution

@[expose] public section

/-! # Exact finite flat contributions of the actual canonical local orientations
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular AlgebraicGeometry.SingularCycles HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every finite flat fibre contribution retains its actual stalk-length factor
on the original canonical complex local orientations.
Source: Fulton, Intersection Theory, §§1.7 and 19.1; Hatcher, Proposition 2.30. -/
theorem finite_flat_canonical_local_contribution
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [SmoothOfRelativeDimension n Y.hom]
    (f : X ⟶ Y) [IsFinite f.left] [Flat f.left] (x : ComplexPoint X)
    (hfinite : ((Point.map f) ⁻¹' {Point.map f x}).Finite)
    (U : Set (ComplexPoint X)) (hU : IsOpen U) (hxU : x ∈ U)
    (hisol : ∀ u ∈ U, Point.map f u = Point.map f x → u = x)
    (v : (ccm3_inverseIdeal f.left (Point.map f x).underlying).subscheme)
    (hv : (ccm3_inverseIdeal f.left (Point.map f x).underlying).subschemeι v = x.underlying)
    (hfin : ccm3_genericLength f.left (Point.map f x).underlying v < ⊤) :
    relativeHomologyMap ℚ (2 * n)
      (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap f)) (Point.map f x))
      (finiteSupportContribution (TopCat.of (ComplexPoint X))
        ((Point.map f) ⁻¹' {Point.map f x}) hfinite (2 * n) ⟨x, rfl⟩
        (complexLocalOrientation X n x)) =
      (genericMultiplicity f.left (Point.map f x).underlying v hfin : ℚ) •
        complexLocalOrientation Y n (Point.map f x) := by
  have hx : x ∈ (pointChart (preferredPointNormalChart X n x)).source := by
    rw [pointChart_preferredPointNormalChart]
    exact mem_localChart_source X n x
  have hy : Point.map f x ∈
      (pointChart (preferredPointNormalChart Y n (Point.map f x))).source := by
    rw [pointChart_preferredPointNormalChart]
    exact mem_localChart_source Y n (Point.map f x)
  have h := finite_flat_fibre_contribution_degree f n x hfinite
    (preferredPointNormalChart X n x) (preferredPointNormalChart Y n (Point.map f x))
    (preferredPointNormalChart_isHolChart X n x)
    (preferredPointNormalChart_isHolChart Y n (Point.map f x)) hx hy U hU hxU hisol v hv hfin
  have hX := preferredPointNormalChart_localClass X n x hx
  have hY := preferredPointNormalChart_localClass Y n (Point.map f x) hy
  exact (congrArg (fun c => relativeHomologyMap ℚ (2 * n)
    (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap f)) (Point.map f x))
    (finiteSupportContribution (TopCat.of (ComplexPoint X))
      ((Point.map f) ⁻¹' {Point.map f x}) hfinite (2 * n) ⟨x, rfl⟩ c)) hX.symm).trans
        (h.trans (congrArg ((genericMultiplicity f.left (Point.map f x).underlying v hfin : ℚ) • ·) hY))

#print axioms finite_flat_canonical_local_contribution
end HodgeLean.Foundations.Motives
