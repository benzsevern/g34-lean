module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentFibres
public import HodgeLean.Adapters.IntersectionProductScaf

@[expose] public section

/-! # Principal boundary cycles as geometric fibres
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The boundary of a dominating integral family component is the difference
of the literal image cycles of its zero and one fibres. -/
theorem component_boundary_eq_fibre_difference
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (hX : IsNoetherian X.left) :
    a3k_piece X y = a3b3_imageCycle (componentFibreToBase X y 0) hX -
      a3b3_imageCycle (componentFibreToBase X y 1) hX := by
  rw [component_fibre_imageCycle_eq_inverseIdealCycle,
    component_fibre_imageCycle_eq_inverseIdealCycle,
    IntersectionProductScaf_piece_fibres X y hy,
    IntersectionProductScaf_parameter_zero_weight,
    IntersectionProductScaf_parameter_one_weight]
  ext x
  simp only [a3m_smul_apply, Function.locallyFinsuppWithin.coe_add,
    Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_neg,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    one_mul, neg_one_mul, sub_eq_add_neg]

/-- Complex dominance supplies the boundary formula for actual component fibres. -/
theorem complex_component_boundary_eq_fibre_difference
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_p X y = genericPoint (a3m_Pn 1))
    (hX : IsNoetherian X.left) :
    a3k_piece X y = a3b3_imageCycle (componentFibreToBase X y 0) hX -
      a3b3_imageCycle (componentFibreToBase X y 1) hX := by
  apply component_boundary_eq_fibre_difference X y _ hX
  change a3n_π (a3n_p X y) = _
  rw [hy, a3k_π_generic]

/-- A principal divisor is a finite rational sum of differences of the
scheme-theoretic zero and one fibres of flat complex-line families. -/
theorem principal_eq_sum_flat_fibre_differences
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (w : X.left) (φ : (cycleComponent X.left w).functionField) (hφ : φ ≠ 0)
    (hX : IsNoetherian X.left) :
    ∃ Z : AlgebraicCycle (a3n_T X).left ℚ,
      (∀ y, Z y ≠ 0 →
        Flat (cycleComponentι (a3n_T X).left y ≫ a3n_p X)) ∧
      a2_principalCycle X.left ℚ w φ =
        ∑ y ∈ (a3m_support_finite Z).toFinset,
          a3m_smul (Z y)
            (a3b3_imageCycle (componentFibreToBase X y 0) hX -
              a3b3_imageCycle (componentFibreToBase X y 1) hX) := by
  obtain ⟨Z, hZ, hbd⟩ := principal_mem_complex_dominant_boundary X w φ hφ
  refine ⟨Z, fun y hy => complex_dominant_component_flat X y (hZ y hy), ?_⟩
  rw [← hbd]
  unfold a3k_bd
  apply Finset.sum_congr rfl
  intro y hy
  rw [complex_component_boundary_eq_fibre_difference X y (hZ y
    ((Set.Finite.mem_toFinset _).mp hy)) hX]

/-- Every nonzero endpoint fibre coefficient has exactly the codimension
of its dominating family component. -/
theorem component_endpoint_fibre_imageCycle_pure
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) (hX : IsNoetherian X.left) :
    ∀ x, a3b3_imageCycle (componentFibreToBase X y c) hX x ≠ 0 →
      Order.coheight x = Order.coheight y := by
  intro x hx
  rw [component_fibre_imageCycle_eq_inverseIdealCycle] at hx
  have hi : a3i_intersectPrime (a3n_T X).left y
      (a3n_σ X c (genericPoint X.left)) (a3n_σ X c x) ≠ 0 := by
    rw [IntersectionProductScaf_sectionDivisor_prime_fibre_apply X c hc y hy x]
    exact hx
  have hz := a3z_intersectPrime_ne_zero (a3n_T X).left y (a3n_σ X c (genericPoint X.left))
    (a3n_σ X c x) hi
  have he := IntersectionProductScaf_section_component_coheight X y hy c hc hz
  rw [a3n_coheight_σ] at he
  exact ENat.add_left_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤) he

end HodgeLean.Foundations.Motives
