module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentFibreClassInvariance
public import HodgeLean.Foundations.Motives.CorrespondenceComponentBoundaryRealization

@[expose] public section

/-! # Vanishing of actual component boundary classes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- A complex-dominant component boundary has zero actual rational cycle
class, including the component's own codimension. -/
theorem component_boundary_class_zero
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_p X y = genericPoint (a3m_Pn 1))
    (p : ℕ) (hX : IsNoetherian X.left) :
    ccm3_cycleClass X p (a3k_piece X y) = 0 := by
  have hy' : a3n_h X y = genericPoint (g3c_P 1) := by
    change a3n_π (a3n_p X y) = _
    rw [hy, a3k_π_generic]
  by_cases hp : (p : ℕ∞) = Order.coheight y
  · rw [component_boundary_eq_fibre_difference X y hy' hX]
    change cycleClassAddHom X p (_ - _) = 0
    rw [map_sub]
    change ccm3_cycleClass X p (a3b3_imageCycle (componentFibreToBase X y 0) hX) -
      ccm3_cycleClass X p (a3b3_imageCycle (componentFibreToBase X y 1) hX) = 0
    exact sub_eq_zero.mpr (component_fibre_class_invariance X y hy p hp.symm hX)
  · exact component_boundary_realization_zero_of_wrong_codim X y hy' hX p hp

#print axioms component_boundary_class_zero
end HodgeLean.Foundations.Motives
