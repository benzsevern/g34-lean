module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFibreStalkLengths
public import HodgeLean.Foundations.Program.SchoenCycleC11Sub

@[expose] public section

/-! # Canonical fibre contributions with the actual point quotient length
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular AlgebraicGeometry.SingularCycles HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every actual finite flat fibre contribution is its original point quotient
length times the original target complex local orientation. The finite length
and isolating neighbourhood are constructed in the proof.
Source: Fulton, Intersection Theory, second edition, §§1.7, 19.1; Hatcher, Proposition 2.30. -/
theorem finite_flat_canonical_contribution_pointLength
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [SmoothOfRelativeDimension n Y.hom]
    (f : X ⟶ Y) [IsFinite f.left] [Flat f.left] (x : ComplexPoint X) :
    let hfinite := HodgeLean.Foundations.Program.s2e_c11_finite_point_fibres X Y f (Point.map f x)
    relativeHomologyMap ℚ (2 * n)
      (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap f)) (Point.map f x))
      (finiteSupportContribution (TopCat.of (ComplexPoint X))
        ((Point.map f) ⁻¹' {Point.map f x}) hfinite (2 * n) ⟨x, rfl⟩
        (complexLocalOrientation X n x)) =
      ((pointFibreLength f.left x.underlying).toNat : ℚ) •
        complexLocalOrientation Y n (Point.map f x) := by
  intro hfinite
  let A := (Point.map f) ⁻¹' {Point.map f x}
  let U : Set (ComplexPoint X) := (A \ {x})ᶜ
  have hU : IsOpen U := (hfinite.diff (t := {x})).isClosed.isOpen_compl
  have hxU : x ∈ U := by
    intro h
    exact h.2 rfl
  have hisol : ∀ u ∈ U, Point.map f u = Point.map f x → u = x := by
    intro u hu hux
    by_contra hne
    exact hu ⟨hux, hne⟩
  have hxs : x.underlying ∈ (ccm3_inverseIdeal f.left (Point.map f x).underlying).support := by
    rw [ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap]
    change (Point.map f x).underlying ∈ closure ({(Point.map f x).underlying} : Set Y.left)
    exact subset_closure (Set.mem_singleton _)
  let v : (ccm3_inverseIdeal f.left (Point.map f x).underlying).subscheme := ⟨x.underlying, hxs⟩
  have hv : (ccm3_inverseIdeal f.left (Point.map f x).underlying).subschemeι v = x.underlying := rfl
  have hclosed : IsClosed ({(Point.map f x).underlying} : Set Y.left) :=
    ((pointEquivClosedPoint Y.hom) ⟨(Point.map f x).left, Over.w (Point.map f x)⟩).2
  have hfin := finite_inverseIdeal_genericLength_lt_top f.left (Point.map f x).underlying hclosed v
  have hm := genericMultiplicity_eq_pointFibreLength f.left (Point.map f x).underlying v
    (by rw [hv]; rfl) hfin
  rw [hv] at hm
  have hnat : genericMultiplicity f.left (Point.map f x).underlying v hfin =
      (pointFibreLength f.left x.underlying).toNat := by
    rw [← hm]
    rfl
  have h := finite_flat_canonical_local_contribution X Y n f x hfinite U hU hxU hisol v hv hfin
  simpa only [hnat] using h

#print axioms finite_flat_canonical_contribution_pointLength
end HodgeLean.Foundations.Motives
