module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatFibreContribution
public import HodgeLean.Foundations.Motives.CorrespondenceUnramifiedPointLength

@[expose] public section

/-! # Actual finite etale fibre contributions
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
pushes forward with coefficient one under a finite etale map.
Source: Fulton, Intersection Theory, second edition, §§1.7 and 19.1;
Hatcher, Algebraic Topology, §2.2, Proposition 2.30. -/
theorem finite_etale_fibre_contribution_unit {X Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    [Smooth X.hom] [Smooth Z.hom] [T1Space (ComplexPoint X)]
    (f : X ⟶ Z) [IsFinite f.left] [Etale f.left] (d : ℕ) (x : ComplexPoint X)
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
      localClassOfChart d (pointChart eZ) (Point.map f x) hz := by
  have hy' : f.left ((ccm3_inverseIdeal f.left (Point.map f x).underlying).subschemeι y) =
      (Point.map f x).underlying := by
    rw [hy]
    rfl
  have hm := unramified_genericMultiplicity_eq_one f.left
    (Point.map f x).underlying y hy' hfin
  have h := finite_flat_fibre_contribution_degree f d x hfinite eX eZ heX heZ
    hx hz U hU hxU hisol y hy hfin
  simpa only [hm, Nat.cast_one, one_smul] using h

#print axioms finite_etale_fibre_contribution_unit
end HodgeLean.Foundations.Motives
