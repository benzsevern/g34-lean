module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentOpenSupportFibreEquiv
public import HodgeLean.Foundations.Motives.CorrespondenceComponentDoubleOpenSupport

@[expose] public section

/-! # Original ambient point values of the component-cover fibre equivalence -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual component-cover fibre equivalence retains the original ambient
scheme inclusion on every original fibre point.
Source: Hartshorne, Algebraic Geometry, II.3. -/
theorem componentOpenSupportComplexFibreEquiv_val
    {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (w : X.left)
    (h : a2r_component X w ⟶ a2r_component Y (f.left w))
    (hcomm : h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left)
    (V : (a2r_component Y (f.left w)).left.Opens) (U : V.toScheme.Opens)
    (g : openScheme (openScheme (a2r_component X w) (h.left ⁻¹ᵁ V))
          ((h.left ∣_ V) ⁻¹ᵁ U) ⟶ openScheme (openScheme (a2r_component Y (f.left w)) V) U)
    (hg : g.left = ((h.left ∣_ V) ∣_ U))
    (y : ComplexPoint (openScheme (openScheme (a2r_component Y (f.left w)) V) U))
    (u : (Point.map g) ⁻¹' ({y} : Set (ComplexPoint (openScheme (openScheme (a2r_component Y (f.left w)) V) U)))) :
    (componentOpenSupportComplexFibreEquiv f w h hcomm V U g hg y u).1 =
      Point.map (componentDoubleOpenInclusion X w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U)) u.1 := by
  simp only [componentDoubleOpenInclusion, Point.map_comp_apply]
  rfl

end HodgeLean.Foundations.Motives
