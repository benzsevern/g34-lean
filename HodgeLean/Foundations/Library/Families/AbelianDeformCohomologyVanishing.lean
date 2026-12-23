module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingProofs

/-! Čech vanishing above the cover size and the cover constructors used with it
(PEL deformation, Unit 8.8).

Claimed: over any field, the all-tuples structure sheaf Čech complex of a finite
ordered affine cover has subsingleton homology in every degree at least the number of
charts; on the self-product of a scheme with a multiplication, separated over the field,
some finite ordered affine cover refines the preimages of a given cover under both
projections and the multiplication at once. The chart constructor
`cechPullbackOfCharts` (Defs module) turns the refinement data into Čech pullbacks.

Not claimed: any statement about sheaf cohomology outside the affine Čech model, any
dimension bound in low degrees, or any comparison between different covers (that is
Unit 8.2 and Unit 8.7). -/

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

open CategoryTheory.CartesianMonoidalCategory (fst snd)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

/-- The all-tuples structure Čech complex has no cohomology in degrees at
least the number of charts.
Source: The Stacks Project (2026), Tags 01FI, 01FJ and 01FM (the ordered Čech
complex, its comparison with the alternating complex, and the homotopy equivalence of
the alternating and the full complex; checked against the ported files'
`stacks` attributes). -/
theorem structureCech_homology_subsingleton_of_card_le
    (X : Over B) (K : X.left.OrderedAffineCover) (n : ℕ) (hn : Fintype.card K.ι ≤ n) :
    Subsingleton ((structureCech X K).homology n) :=
  structureCech_homology_subsingleton_of_card_le_aux X K n hn

/-- Common affine refinement of the self-product for the two projections and the
multiplication.
Source: Mathlib `AlgebraicGeometry.IsAffineHom.of_comp` (a morphism from an affine
scheme to a scheme separated over the base is affine, so each triple preimage
intersection of an affine product chart is affine; checked against Mathlib). -/
theorem exists_kunneth_addition_cover
    (A : Over B) [MonObj A] [IsSeparated A.hom] (K : A.left.OrderedAffineCover) :
    ∃ P : (A ⊗ A).left.OrderedAffineCover,
      (∀ i, ∃ j, P.U i ≤ (fst A A).left ⁻¹ᵁ K.U j) ∧
      (∀ i, ∃ j, P.U i ≤ (snd A A).left ⁻¹ᵁ K.U j) ∧
      (∀ i, ∃ j, P.U i ≤ μ[A].left ⁻¹ᵁ K.U j) :=
  exists_kunneth_addition_cover_aux A K

example (X : Over B) (K : X.left.OrderedAffineCover) (n : ℕ)
    (hn : Fintype.card K.ι ≤ n) :
    Subsingleton ((structureCech X K).homology (n + 1)) :=
  structureCech_homology_subsingleton_of_card_le X K (n + 1) (hn.trans n.le_succ)

#print axioms structureCech_homology_subsingleton_of_card_le
#print axioms exists_kunneth_addition_cover

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
