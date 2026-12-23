module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceCycleLinear

@[expose] public section

/-! # Degree separation for component boundaries
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Realization vanishes when every nonzero cycle coefficient has
codimension different from the requested degree. -/
theorem cycleClass_zero_of_no_matching_codim
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (γ : AlgebraicCycle X.left ℚ)
    (hγ : ∀ x, γ x ≠ 0 → Order.coheight x ≠ (p : ℕ∞)) :
    ccm3_cycleClass X p γ = 0 := by
  have he : ccm3_cycleClass X p γ = ccm3_cycleClass X p 0 := by
    unfold ccm3_cycleClass
    apply finsum_congr
    intro x
    have hx : γ x.1 = 0 := by
      by_contra hn
      exact hγ x.1 hn x.2
    change γ x.1 • _ = (0 : ℚ) • _
    rw [hx]
  exact he.trans (cycleClassAddHom X p).map_zero

/-- An endpoint fibre realizes as zero outside the codimension of its
dominating family component. -/
theorem component_endpoint_realization_zero_of_wrong_codim
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) (hX : IsNoetherian X.left)
    (p : ℕ) (hp : (p : ℕ∞) ≠ Order.coheight y) :
    ccm3_cycleClass X p (a3b3_imageCycle (componentFibreToBase X y c) hX) = 0 := by
  apply cycleClass_zero_of_no_matching_codim
  intro x hx he
  exact hp (he.symm.trans (component_endpoint_fibre_imageCycle_pure X y hy c hc hX x hx))

/-- A dominating component's entire boundary realizes as zero outside its
codimension, without a homogeneity assumption on the surrounding chain. -/
theorem component_boundary_realization_zero_of_wrong_codim
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (hX : IsNoetherian X.left) (p : ℕ) (hp : (p : ℕ∞) ≠ Order.coheight y) :
    ccm3_cycleClass X p (a3k_piece X y) = 0 := by
  rw [component_boundary_eq_fibre_difference X y hy hX]
  change (cycleClassAddHom X p) (_ - _) = 0
  rw [map_sub]
  change ccm3_cycleClass X p (a3b3_imageCycle (componentFibreToBase X y 0) hX) -
    ccm3_cycleClass X p (a3b3_imageCycle (componentFibreToBase X y 1) hX) = 0
  rw [component_endpoint_realization_zero_of_wrong_codim X y hy 0 (Or.inl rfl) hX p hp,
    component_endpoint_realization_zero_of_wrong_codim X y hy 1 (Or.inr rfl) hX p hp,
    sub_self]

end HodgeLean.Foundations.Motives
