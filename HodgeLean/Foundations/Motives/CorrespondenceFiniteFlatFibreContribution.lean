module

public import HodgeLean.Foundations.Motives.CorrespondenceIsolatedFibrePushforward
public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.RamifiedProofs

@[expose] public section

/-! # Actual finite-flat fibre contributions and their local multiplicities
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular AlgebraicGeometry.SingularCycles HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual finite-support contribution of one normalized complex chart
pushes forward with the original fibre stalk-length multiplicity.
Source: Fulton, Intersection Theory, second edition, §§1.7 and 19.1;
Hatcher, Algebraic Topology, §2.2, Proposition 2.30. -/
theorem finite_flat_fibre_contribution_degree {X Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    [Smooth X.hom] [Smooth Z.hom] [T1Space (ComplexPoint X)]
    (f : X ⟶ Z) [IsFinite f.left] [Flat f.left] (d : ℕ) (x : ComplexPoint X)
    (hfinite : ((Point.map f) ⁻¹' {Point.map f x}).Finite)
    (eX : OpenPartialHomeomorph (ComplexPoint X) ((Fin 0 → ℂ) × (Fin d → ℂ)))
    (eZ : OpenPartialHomeomorph (ComplexPoint Z) ((Fin 0 → ℂ) × (Fin d → ℂ)))
    (heX : a3b4_IsHolChart X.hom eX) (heZ : a3b4_IsHolChart Z.hom eZ)
    (hx : x ∈ (pointChart eX).source) (hz : Point.map f x ∈ (pointChart eZ).source)
    (U : Set (ComplexPoint X)) (hU : IsOpen U) (hxU : x ∈ U)
    (hisol : ∀ u ∈ U, Point.map f u = Point.map f x → u = x)
    (y : (ccm3_inverseIdeal f.left (Point.map f x).underlying).subscheme)
    (hy : (ccm3_inverseIdeal f.left (Point.map f x).underlying).subschemeι y = x.underlying)
    (hfin : ccm3_genericLength f.left (Point.map f x).underlying y < ⊤) :
    relativeHomologyMap ℚ (2 * d)
      (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap f)) (Point.map f x))
      (finiteSupportContribution (TopCat.of (ComplexPoint X))
        ((Point.map f) ⁻¹' {Point.map f x}) hfinite (2 * d) ⟨x, rfl⟩
        (localClassOfChart d (pointChart eX) x hx)) =
      (genericMultiplicity f.left (Point.map f x).underlying y hfin : ℚ) •
        localClassOfChart d (pointChart eZ) (Point.map f x) hz := by
  exact (fibre_contribution_pushforward_isolated
    (TopCat.ofHom (Point.continuousMap f)) x hfinite U hU hxU hisol (2 * d)
      (localClassOfChart d (pointChart eX) x hx)).trans
        (finite_flat_local_degree_aux f d x eX eZ heX heZ hx hz U hU hxU hisol y hy hfin)

#print axioms finite_flat_fibre_contribution_degree
end HodgeLean.Foundations.Motives
