module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB1B4Proofs

/-! # Graph signs of the tensor difference

Implication from the local chart and marking in G34 v1.5, proof of thm:transfer.
The sign comparison requires normalized lifts and involutive half-period actions. -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory
open GoodReductionJacobian TopologicalSpace
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1B4

open BoundaryPeriodTorus

local notation "F" => boundary_g34_universalFamily
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

/-- Matching graph signs of involutive actions give a normalized difference lift
whose graph signs are all one.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3,
for normalized lifts; G34 v1.5, §6, proof of thm:transfer, TeX lines 369–371. -/
theorem graph_tensorDifference_signValues (m : wtr_Domain 4) :
    let X := ((F).univ m).X
    let i := ι[X].left
    let z := η[X].left
    ∀ (L M : Line X.left) (NL : NormalizedInversion L i z)
      (NM : NormalizedInversion M i z) (s : Λ → ℂ),
      GraphSignValues m L NL s → GraphSignValues m M NM s →
      (∀ l : Λ, let x := (graphPeriodPoint m ((2 : ℝ)⁻¹) l).left
        ∀ hx : x ≫ i = x,
          let a := fixedLineAction L i x hx NL.iso
          let b := fixedLineAction M i x hx NM.iso
          a ≪≫ a = Iso.refl _ ∧ b ≪≫ b = Iso.refl _) →
      ∃ ND : NormalizedInversion (L.tensor M.dual) i z,
        ND.iso = tensorDifferenceLift L M i NL.iso NM.iso ∧
        GraphSignValues m (L.tensor M.dual) ND (fun _ : Λ ↦ (1 : ℂ)) :=
  graph_tensorDifference_signValues_aux m

#print axioms graph_tensorDifference_signValues

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1B4
