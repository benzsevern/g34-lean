module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)

namespace G34PaperHmwcProofs

/-- The class of the resolved cycle word is the W4 class in every compatible transport frame.
Source: G34 v1.5, §6, proof of Lemma 6.1 (TeX line 359; checked against source). -/
theorem wordClass_transportFrame_aux {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H)
    (slots : ∀ i j, ResolvedSlotFamily R i j) :
    WordClassAgreement R (resolvedCycleClass R slots) := by
  intro frame hframe i p
  haveI := wtr_domain_simplyConnectedSpace 4
  let path := Path.Homotopic.Quotient.mk
    (PathConnectedSpace.somePath (R.projection i p) (⟨0, wtr_zero_mem 4⟩ : B))
  have hframeAt : transportFrame (R.projection i p) = frame (R.projection i p) :=
    (transportFrame_eq _ path).trans (hframe _ path).symm
  rw [resolvedCycleClass, hframeAt]
  apply congrArg (frame (R.projection i p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Top.restrictedHilbertClass, (slots i j).ambient.ideal p]

end G34PaperHmwcProofs

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34PaperHmwcProofs.wordClass_transportFrame_aux
