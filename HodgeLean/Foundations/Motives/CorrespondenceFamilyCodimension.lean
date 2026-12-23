module

public import HodgeLean.Foundations.Motives.CorrespondenceComplexFamilyFlatness

@[expose] public section

/-! # Codimension along distinguished family sections
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Specialization of a complex-dominant component to a parameter section
retains at least its ambient codimension on that section. -/
theorem component_codim_le_of_specializes_to_section
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_p X y = genericPoint (a3m_Pn 1))
    (c : ℂ) (x : X.left) (hspec : y ⤳ a3n_σ X c x) :
    Order.coheight y ≤ Order.coheight x := by
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hyne : y ≠ a3n_σ X c x := by
    intro he
    have hp := hy
    rw [he, a3k_p_σ] at hp
    have hzero := a3n_height_eq_zero_of_isClosed (a3n_pt c a3n_o) (a3n_isClosed_pt c)
    rw [hp, a3n_height_genericPoint_P1] at hzero
    exact one_ne_zero hzero
  have hlt := a3y_coheight_lt hspec hyne
  rw [a3n_coheight_σ] at hlt
  exact (ENat.lt_add_one_iff (a3c_coheight_ne_top X.left x)).mp hlt

end HodgeLean.Foundations.Motives
