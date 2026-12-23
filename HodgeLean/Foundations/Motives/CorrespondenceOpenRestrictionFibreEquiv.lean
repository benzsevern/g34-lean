module

public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

@[expose] public section

/-! # Original complex fibres under restriction to actual open subschemes -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restricting a scheme morphism over an actual target open retains the
original complex fibre, by the original source open-inclusion map.
Source: Hartshorne, Algebraic Geometry, II.3, restriction to open subschemes. -/
def openRestrictionComplexFibreEquiv
    {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) (U : Y.left.Opens)
    (g : openScheme X (f.left ⁻¹ᵁ U) ⟶ openScheme Y U)
    (hg : g ≫ openInclusion Y U = openInclusion X (f.left ⁻¹ᵁ U) ≫ f)
    (y : ComplexPoint (openScheme Y U)) :
    (Point.map g) ⁻¹' ({y} : Set (ComplexPoint (openScheme Y U))) ≃
      (Point.map f) ⁻¹' ({Point.map (openInclusion Y U) y} : Set (ComplexPoint Y)) := by
  let i := openInclusion X (f.left ⁻¹ᵁ U)
  let j := openInclusion Y U
  have hi : Function.Injective (Point.map i) := by
    intro a b hab
    apply (openEquiv X (f.left ⁻¹ᵁ U)).injective
    exact Subtype.ext hab
  have hj : Function.Injective (Point.map j) := by
    intro a b hab
    apply (openEquiv Y U).injective
    exact Subtype.ext hab
  have hcomm (u : ComplexPoint (openScheme X (f.left ⁻¹ᵁ U))) :
      Point.map f (Point.map i u) = Point.map j (Point.map g u) := by
    rw [← Point.map_comp_apply, ← hg, Point.map_comp_apply]
  let φ : (Point.map g) ⁻¹' ({y} : Set (ComplexPoint (openScheme Y U))) →
      (Point.map f) ⁻¹' ({Point.map j y} : Set (ComplexPoint Y)) := fun u =>
    ⟨Point.map i u.1, (hcomm u.1).trans (congrArg (Point.map j) u.2)⟩
  apply Equiv.ofBijective φ
  constructor
  · intro a b hab
    apply Subtype.ext
    exact hi (congrArg Subtype.val hab)
  · intro z
    have hzU : z.1 ∈ Point.overOpen (f.left ⁻¹ᵁ U) := by
      change f.left z.1.underlying ∈ U
      have he : f.left z.1.underlying = (Point.map j y).underlying := by
        simpa only [Point.underlying_map] using congrArg Point.underlying z.2
      rw [he, Point.underlying_map]
      exact y.underlying.property
    let u := (openEquiv X (f.left ⁻¹ᵁ U)).symm ⟨z.1, hzU⟩
    have hu : Point.map i u = z.1 :=
      congrArg Subtype.val ((openEquiv X (f.left ⁻¹ᵁ U)).apply_symm_apply ⟨z.1, hzU⟩)
    have hgu : Point.map g u = y := by
      apply hj
      exact (hcomm u).symm.trans ((congrArg (Point.map f) hu).trans z.2)
    exact ⟨⟨u, hgu⟩, Subtype.ext hu⟩

end HodgeLean.Foundations.Motives
