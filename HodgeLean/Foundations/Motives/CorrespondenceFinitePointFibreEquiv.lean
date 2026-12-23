module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFibreStalkLengths
public import Other.AlgebraicGeometry.ComplexPoint.ClosedImmersion

@[expose] public section

/-! # Actual analytic fibre points and unreduced inverse-image scheme points
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual complex fibre is equivalent to the point set of the literal
unreduced inverse-image subscheme. The forward map is the original underlying
scheme point, without replacing the fibre by an equal-cardinality set.
Source: Hartshorne, Algebraic Geometry, II.3; Mathlib, pointEquivClosedPoint. -/
def finitePointFibreEquivInverseIdeal
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsFinite f.left] (y : ComplexPoint Y) :
    (Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y)) ≃
      (ccm3_inverseIdeal f.left y.underlying).subscheme := by
  let J := ccm3_inverseIdeal f.left y.underlying
  have hyclosed : IsClosed ({y.underlying} : Set Y.left) :=
    ((pointEquivClosedPoint Y.hom) ⟨y.left, Over.w y⟩).2
  have hs : (J.support : Set X.left) = f.left ⁻¹' {y.underlying} := by
    dsimp only [J]
    rw [ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap]
    change f.left ⁻¹' (ccm3_primeIdeal Y.left y.underlying).support = _
    rw [ccm3_primeIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change f.left ⁻¹' closure ({y.underlying} : Set Y.left) = _
    rw [hyclosed.closure_eq]
  letI : IsArtinianScheme J.subscheme := finite_inverseIdeal_isArtinian f.left y.underlying hyclosed
  let φ : (Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y)) → J.subscheme := fun x =>
    ⟨x.val.underlying, by
      change x.val.underlying ∈ (J.support : Set X.left)
      rw [hs]
      exact congrArg Point.underlying x.property⟩
  apply Equiv.ofBijective φ
  constructor
  · intro a b h
    apply Subtype.ext
    apply underlying_injective_of_locallyOfFiniteType
    exact congrArg Subtype.val h
  · intro v
    have hclosed : IsClosed ({J.subschemeι v} : Set X.left) := by
      simpa only [Set.image_singleton] using
        J.subschemeι.isClosedMap ({v} : Set J.subscheme) isClosed_singleton
    let x : ComplexPoint X := Over.homMk
      (pointOfClosedPoint X.hom (J.subschemeι v) hclosed) (by simp)
    have hx : x.underlying = J.subschemeι v :=
      pointOfClosedPoint_apply X.hom (J.subschemeι v) hclosed _
    have hfx : Point.map f x = y := by
      apply underlying_injective_of_locallyOfFiniteType
      change f.left x.underlying = y.underlying
      rw [hx]
      have hv := v.property
      change v.val ∈ (J.support : Set X.left) at hv
      rw [hs] at hv
      exact hv
    refine ⟨⟨x, hfx⟩, ?_⟩
    apply Subtype.ext
    exact hx

example (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsFinite f.left] (y : ComplexPoint Y)
    (x : (Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y))) :
    (finitePointFibreEquivInverseIdeal X Y f y x).val = x.val.underlying := rfl

#print axioms finitePointFibreEquivInverseIdeal
end HodgeLean.Foundations.Motives
