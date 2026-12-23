module

public import HodgeLean.Adapters.NormalConeB4aGysinNormalDisk
public import HodgeLean.Adapters.NormalConeB4aClassMultiplicityLocal

@[expose] public section

/-! # Propagation of normal evaluations within a smooth support chart -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicTopology.Singular

/-- The normal evaluation of any supported class is constant on the support
inside the flattened neighborhood of its base point. -/
theorem a3b4a_gysin_normal_evaluation_locally_constant
    {M : Type} [TopologicalSpace M] {r c : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : M) (hx : x ∈ e.source) (hxS : x ∈ S)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of M) Sᶜ) (2 * c))
    (y : M) (hy : y ∈ e.source) (hyS : y ∈ S)
    (hyW : y ∈ flattenedSupportNeighborhood (Fin r → ℂ) c e x hx) :
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e y hy) S) β)
      (flattenedSupportNormalClass (Fin r → ℂ) c e y hy S hS ((hS y hy).mp hyS)) =
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e x hx) S) β)
      (flattenedSupportNormalClass (Fin r → ℂ) c e x hx S hS ((hS x hx).mp hxS)) := by
  let W := flattenedSupportNeighborhood (Fin r → ℂ) c e x hx
  let α := relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap W S) β
  let m := relativeCohomologyEquivDualHomology ℚ _ (2 * c) α
    (flattenedSupportNormalClass (Fin r → ℂ) c e x hx S hS ((hS x hx).mp hxS))
  have hα := a3b4a_classLocal_eq_smul_normalCoclass e S hS x hx hxS α m rfl
  exact a3b4a_gysin_normal_evaluation_of_local_normalization e S hS y hy
    ((hS y hy).mp hyS) β m W W.isOpen hyW
    (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) c e x hx) hα

open AlgebraicGeometry

/-- Correct normal evaluations on a set accumulating at a smooth support point
imply the exact cycle multiplicity at that point. -/
theorem a3b4a_gysin_normal_evaluation_of_closure
    {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of ℂ)) [Smooth q]
    [QuasiCompact q] [IsSeparated q] (γ : AlgebraicCycle Z ℚ) {r c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin r → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart q e)
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport q γ ↔ (e y).2 = 0)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an q) (a3b4_cycleSupport q γ)ᶜ) (2 * c))
    (D : Set (ComplexPoint (Over.mk q)))
    (hD : ∀ y ∈ D, ∃ hy : y ∈ e.source, ∃ hyS : y ∈ a3b4_cycleSupport q γ,
      relativeCohomologyEquivDualHomology ℚ _ (2 * c)
        (relativeCohomologyMap ℚ (2 * c)
          (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e y hy)
            (a3b4_cycleSupport q γ)) β)
        (flattenedSupportNormalClass (Fin r → ℂ) c e y hy
          (a3b4_cycleSupport q γ) hS ((hS y hy).mp hyS)) = a3b4_multiplicity q γ y)
    (x : ComplexPoint (Over.mk q)) (hx : x ∈ e.source)
    (hxS : x ∈ a3b4_cycleSupport q γ) (hxD : x ∈ closure D) :
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e x hx)
          (a3b4_cycleSupport q γ)) β)
      (flattenedSupportNormalClass (Fin r → ℂ) c e x hx
        (a3b4_cycleSupport q γ) hS ((hS x hx).mp hxS)) = a3b4_multiplicity q γ x := by
  obtain ⟨W, _, hxW, hm⟩ :=
    a3b4a_classMultiplicity_locally_constant q γ e he hS x hx hxS
  let V := flattenedSupportNeighborhood (Fin r → ℂ) c e x hx
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff.mp hxD
    ((V : Set _) ∩ W) (V.isOpen.inter W.isOpen)
    ⟨mem_flattenedSupportNeighborhood (Fin r → ℂ) c e x hx, hxW⟩
  obtain ⟨hyE, hyS, heval⟩ := hD y hyD
  have hlocal := a3b4a_gysin_normal_evaluation_locally_constant e
    (a3b4_cycleSupport q γ) hS x hx hxS β y hyE hyS hy.1
  exact hlocal.symm.trans (heval.trans (hm y hy.2 hyS))

end HodgeLean.Adapters
