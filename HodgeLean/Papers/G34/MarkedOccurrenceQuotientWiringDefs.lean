module

public import HodgeLean.Papers.G34.MarkedSignedOccurrenceDegreesDefs
import HodgeLean.Papers.G34.MarkedPrimitiveImageCount
import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectorsChecks
public import HodgeLean.Foundations.AbelianQuotient.ScaledProjector

/-! Choices of ordered complements and projections on the marked family. -/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native HodgeLean.RealDefs
open scoped BigOperators CategoryTheory.MonObj

namespace HodgeLean.Papers.G34
open MarkedSupplierProjectors

local notation "Copies" => SignedCopies support expansion.weight
local notation "J" => MarkedOccurrenceData.jac
local notation "S" => (fun s b => AbelianQuotient.imageSubvariety (MarkedOccurrenceData.numerator s b))

local notation "complements" => signedCopies_ordered_complements support expansion.weight J S

/-- Number of signed copies in the selected marked ordering.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
@[expose] public def markedOrderedComplementCount : ℕ :=
  (complements).choose

/-- The selected ordering enumerates the signed copies of the retained expansion.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
@[expose] public def markedOrderedComplementEquiv : Fin markedOrderedComplementCount ≃ Copies :=
  (complements).choose_spec.choose

/-- The canonical complement of each embedded numerator image on each marked fibre: the image
of the complementary numerator `[|H′|] - N₀e′` of the cyclotomic numerator `N₀e′` of the
copy's term. It depends only on the term, not on the copy, and it is stable under the deck
maps of the term's subgroup (`markedOrderedComplements_kernel_deck_stable`).
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (each factor is `im(N₀e′)` for a rational
idempotent `e′` of `ℚ[H′]`, with `N₀e′ ∈ ℤ[G]`), TeX lines 283-308 of
weil-qsqrt3-v1.5.tex (checked against source). -/
@[expose] public def markedOrderedComplements :
    ∀ s : PrintedCoverIndex, Copies → AbelianQuotient.Subvariety (J s) :=
  fun s k => AbelianQuotient.imageSubvariety
    (AbelianQuotient.projectorDifference (MarkedOccurrenceData.numerator s k.1)
      (Nat.card (expansion.subgroup k.1.val)))

local notation "orderedKernels" => (fun s j =>
  markedOrderedComplements s (markedOrderedComplementEquiv j))
local notation "markedQuotientChoices" => ordered_complement_quotients_of_subvarieties J orderedKernels

/-- The selected quotient by the ordered marked complement.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
@[expose] public def markedComplementQuotient (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) : AbelianQuotient.Projection (orderedKernels s j) :=
  (markedQuotientChoices).choose s j

end HodgeLean.Papers.G34
