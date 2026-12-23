module

public import HodgeLean.Adapters.IntersectionProductBlochChain
public import HodgeLean.Adapters.IntersectionProductBlochLine
public import HodgeLean.Adapters.IntersectionProductBlochGraph
public import HodgeLean.Foundations.Motives.CorrespondencePrincipalParameter

@[expose] public section

/-! # Boundary contributions away from the two distinguished fibres
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Classical
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- A principal family divisor vanishes when its component misses both
distinguished section supports. -/
theorem principal_family_cycle_eq_zero_of_avoids_sections
    (X : Over (Spec ↧ℂ)) [IsProper X.hom]
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (havoid : ∀ d ∈ closure ({y} : Set (a3n_T X).left),
      d ∉ Set.range (a3n_σ X 0) ∪ Set.range (a3n_σ X 1)) :
    a3o_cyc X y hy = 0 := by
  ext d
  by_contra hd
  have hd' : a3o_cyc X y hy d ≠ 0 := hd
  obtain ⟨D, hD, _, _⟩ := a3z_principalCycle_ne_zero (a3n_T X).left y
    (a3o_φ X y hy) (a3o_φ_ne_zero X y hy) d hd'
  have hdy : d ∈ closure ({y} : Set (a3n_T X).left) := by
    rw [← hD]
    exact specializes_iff_mem_closure.mp (a3z_specializes_pt y D)
  exact havoid d hdy (a3o_cyc_supp X y hy d hd')

/-- A component with non-generic complex parameter misses both boundary
sections when its integral parameter is generic. -/
theorem principal_family_avoids_sections_of_non_generic_parameter
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left)
    (hy : a3n_h X y = genericPoint (g3c_P 1))
    (hng : a3n_p X y ≠ genericPoint (a3m_Pn 1)) :
    ∀ d ∈ closure ({y} : Set (a3n_T X).left),
      d ∉ Set.range (a3n_σ X 0) ∪ Set.range (a3n_σ X 1) := by
  intro d hd
  have hspec : a3n_p X y ⤳ a3n_p X d :=
    (specializes_iff_mem_closure.mpr hd).map (a3n_p X).continuous
  have heq : a3n_p X y = a3n_p X d := by
    by_contra hne
    exact hng (a3k_P1_eq_generic hspec hne)
  have hdgen : a3n_h X d = genericPoint (g3c_P 1) := by
    change a3n_π (a3n_p X d) = _
    rw [← heq]
    exact hy
  intro hsec
  rcases hsec with h0 | h1
  · exact a3k_not_mem_range_σ X hdgen 0 (Or.inl rfl) h0
  · exact a3k_not_mem_range_σ X hdgen 1 (Or.inr rfl) h1

/-- A chain member with non-generic complex parameter contributes zero boundary. -/
theorem principal_family_piece_zero_of_non_generic_parameter
    (X : Over (Spec ↧ℂ)) [IsProper X.hom] (y : (a3n_T X).left)
    (hng : a3n_p X y ≠ genericPoint (a3m_Pn 1)) : a3k_piece X y = 0 := by
  by_cases hy : a3n_h X y = genericPoint (g3c_P 1)
  · rw [a3k_piece_of_dom X y hy,
      principal_family_cycle_eq_zero_of_avoids_sections X y hy
        (principal_family_avoids_sections_of_non_generic_parameter X y hy hng)]
    exact a3k_pushforward_zero (a3n_q X).left
  · simp only [a3k_piece, dif_neg hy]

/-- The boundary sum only needs the members with generic complex parameter. -/
theorem principal_boundary_eq_complex_generic_sum
    (X : Over (Spec ↧ℂ)) [IsProper X.hom] (Z : AlgebraicCycle (a3n_T X).left ℚ) :
    a3k_bd X Z =
      ∑ y ∈ (a3m_support_finite Z).toFinset.filter
        (fun y => a3n_p X y = genericPoint (a3m_Pn 1)),
        a3m_smul (Z y) (a3k_piece X y) := by
  unfold a3k_bd
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hgen : a3n_p X y = genericPoint (a3m_Pn 1)
  · simp only [if_pos hgen]
  · rw [if_neg hgen, principal_family_piece_zero_of_non_generic_parameter X y hgen]
    ext d
    simp [a3m_smul_apply]

end HodgeLean.Foundations.Motives
