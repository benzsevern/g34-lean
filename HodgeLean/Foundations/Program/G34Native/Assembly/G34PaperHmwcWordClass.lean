module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcWordClassProofs

/-! # G34 word classes in the transport frame

Scope: implication from the supplied slots of a resolved Hilbert word to its W4 class
equation in every compatible frame. The equation gives row 48 of the paper-family
assembly.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- The class of the resolved cycle word is the W4 class in every compatible transport frame.
Source: G34 v1.5, §6, proof of Lemma 6.1 (TeX line 359; checked against source). -/
theorem wordClass_transportFrame {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H)
    (slots : ∀ i j, ResolvedSlotFamily R i j) :
    WordClassAgreement R (resolvedCycleClass R slots) :=
  G34PaperHmwcProofs.wordClass_transportFrame_aux R slots

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.wordClass_transportFrame
