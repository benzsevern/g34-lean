module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFlatSlotFamilyProofs

/-! # Flat families for the resolved G34 Hilbert slots

A resolved Hilbert word supplies the universal ideal for each selected slot. The pullback
along the slot map gives the flat family, its codimension-four bound, and its marked fibres
for `G34PaperHmwc.hmwc_of_inputs`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hilbert HodgeLean.Foundations.Library.Families.WeilModuli
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- The pullback of the universal flat closed subscheme along a resolved slot.
Source: G34 v1.5, §6, proof of Lemma 6.1 `lem:locus`,
`weil-qsqrt3-v1.5.tex` lines 357–359 (checked against source). -/
theorem flatHilbertSlotFamily {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H) (i : R.index) (j : Fin (R.length i)) :
    Nonempty (ResolvedSlotFamily R i j) :=
  G34PaperHmwcProofs.flatHilbertSlotFamily_aux R i j

#print axioms flatHilbertSlotFamily

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
