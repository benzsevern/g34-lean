module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalizedPrimeClass
public import HodgeLean.Foundations.Motives.CorrespondenceSupportForgetting
public import HodgeLean.RealDefs.Filtration
public import HodgeLean.Adapters.NormalConeB4aClassExistsPure

@[expose] public section

/-! # De Rham images of normalized relative prime classes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open Classical
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The ordinary rational image of a normalized relative prime class is the actual
component sheaf class, without a universal-neighborhood restriction. -/
theorem normalized_prime_absolute_field_comparison
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (x : X.left) (hx : Order.coheight x = c)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)) c β) :
    singularToFieldCohomology ℚ X (2 * c)
      (relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
          (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ)
        (2 * c) β) =
      cycleComponentSheafClass X x hx := by
  have h := normalized_prime_field_comparison X c x hx β hβ
  have he := relativeCohomologyToAbsolute_univ_restriction ℚ
    (TopCat.of (ComplexPoint X))
    (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ))) (2 * c) β
  exact (congrArg (singularToFieldCohomology ℚ X (2 * c)) he.symm).trans h

/-- Every prime component has a normalized relative rational representative whose
ordinary de Rham image is the actual component class's de Rham image. -/
theorem normalized_prime_deRham_representative
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (x : X.left) (hx : Order.coheight x = c) :
    ∃ β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
        (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ) (2 * c),
      a3b4_IsCycleClass X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)) c β ∧
      fieldToDeRhamCohomology ℚ X (2 * c)
        (singularToFieldCohomology ℚ X (2 * c)
          (relativeCohomologyToAbsolute ℚ
            (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
              (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single x (1 : ℚ)))ᶜ)
            (2 * c) β)) =
        fieldToDeRhamCohomology ℚ X (2 * c) (cycleComponentSheafClass X x hx) := by
  obtain ⟨β, hβ⟩ := a3b4a_cycleClass_exists_of_codimension X.hom
    (Function.locallyFinsuppWithin.single x (1 : ℚ)) c (by
      intro ξ hξ
      have he : ξ = x := by
        by_contra hne
        have hn : Function.locallyFinsuppWithin.single x (1 : ℚ) ξ ≠ 0 := hξ
        exact hn (by simp only [Function.locallyFinsuppWithin.single_apply, if_neg hne])
      subst ξ
      exact le_of_eq hx.symm)
  exact ⟨β, hβ, congrArg (fieldToDeRhamCohomology ℚ X (2 * c))
    (normalized_prime_absolute_field_comparison X c x hx β hβ)⟩

end HodgeLean.Foundations.Motives
