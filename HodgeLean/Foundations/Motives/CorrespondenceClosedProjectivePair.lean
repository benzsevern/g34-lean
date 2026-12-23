module

public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.WitnessSelection.StageTwo.ProjectivePairClosedImmersionFormula

@[expose] public section

/-! # Simultaneous Boolean models for actual projective analytic pairs
-/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry Topology
open HodgeLean.Foundations.Program HodgeLean.WitnessSelection.StageTwo
namespace HodgeLean.Foundations.Motives

/-- An actual closed immersion into a projective complex scheme has a
simultaneous Boolean realization with that ambient complex-point space.
Source: Bochnak, Coste and Roy (1998), §§2.1–2.2; Hartshorne, II.2 and II.7. -/
theorem closedImmersion_boolean_pair
    (X : Over (Spec ↧ℂ)) [IsProjective X.hom]
    {A : Over (Spec ↧ℂ)} (s : A ⟶ X) [IsClosedImmersion s.left] :
    ∃ (N : ℕ) (f b : s2v_t11b_Formula N) (h : ComplexPoint X ≃ₜ f.realize),
      ∀ x, x ∈ Set.range (Point.map s) ↔ (h x).val ∈ b.realize := by
  classical
  let P := Classical.choice (IsProjective.nonempty_presentation (f := X.hom))
  obtain ⟨h, hh⟩ := s2e_c11_projective_comparison_aux P.ambientDimension
  let i : X ⟶ Over.mk
      (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec ↧ℂ)) := P.overImmersion
  letI : IsClosedImmersion i.left := P.isClosedImmersion
  letI : IsClosedImmersion (s ≫ i).left := by
    change IsClosedImmersion (s.left ≫ i.left)
    infer_instance
  let e := fun x : ComplexPoint X =>
    s2e_pair_projectiveRealMatrix P.ambientDimension (h.symm (Point.map i x))
  have he : IsClosedEmbedding e :=
    (s2e_pair_projectiveRealMatrix_isClosedEmbedding _).comp
      (h.symm.isClosedEmbedding.comp (ComplexPoint.isClosedEmbedding_map_of_closedImmersion i))
  obtain ⟨f, hf⟩ := s2e_pair_closed_immersion_formula X i h hh
  obtain ⟨b, hb⟩ := s2e_pair_closed_immersion_formula _ (s ≫ i) h hh
  let E : ComplexPoint X ≃ₜ f.realize :=
    he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hf.symm)
  refine ⟨_, f, b, E, ?_⟩
  intro x
  change x ∈ Set.range (Point.map s) ↔ e x ∈ b.realize
  rw [hb]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, he.injective hy⟩

#print axioms closedImmersion_boolean_pair
end HodgeLean.Foundations.Motives
