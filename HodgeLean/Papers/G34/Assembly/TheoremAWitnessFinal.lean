module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.TheoremAWitness
public import HodgeLean.Papers.G34.Assembly.Prop46SchoenFinal
public import HodgeLean.Papers.G34.Assembly.Prop46SchoenCoords
public import HodgeLean.Papers.G34.Assembly.Prop46Kunneth
public import HodgeLean.Papers.G34.Assembly.Prop46FactorTail
public import HodgeLean.Papers.G34.Assembly.Prop46SchoenSigned
public import HodgeLean.Papers.G34.Assembly.Prop46PulledInvariant

/-!
# Schoen final (S2, S3): `G34Cor47Supply` and the text of `hCor47`

* `g34Cor47Supply_holds`: the six h46 rows behind `hCor47` together, from
  `markedComplementCoords_supplied`, S1 `Prop46.markedSchoenInput_holds`,
  `schoenKunnethPairing_supplied`, `schoenFactorTailPairing_supplied`,
  `schoenSignedComponent_supplied` and `pulledCoupledInvariant` (the shape of
  `g34_hf5_supply_of_five`, without importing its Checks module);
* `theoremA_hCor47_holds`: the text of the hypothesis `hCor47` of
  `G34TopOfOpenUnread.g34_actual_theoremA_of_open''`, by `theoremA_hCor47_of_supply`.

S3 supplies the hypothesis text `hCor47` only.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.TheoremAWitness

open HodgeLean.Papers.G34

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **Schoen final (S2).** The six inputs behind `hCor47` hold together.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6 (`prop:supply`, lines 283-311),
Steps 1-3, and Corollary 4.7 (`cor:everymember`, lines 313-320); `G34Cor47Supply`. -/
public theorem g34Cor47Supply_holds : G34Cor47Supply :=
  ⟨Prop46.markedComplementCoords_supplied, Prop46.markedSchoenInput_holds,
    Prop46.schoenKunnethPairing_supplied, Prop46.schoenFactorTailPairing_supplied,
    Prop46.schoenSignedComponent_supplied, Prop46.pulledCoupledInvariant⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **Schoen final (S3).** The text of the hypothesis `hCor47` of
`G34TopOfOpenUnread.g34_actual_theoremA_of_open''`: the Weil property on every Prym fibre over the
retained slit patch meeting the unit germ.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Corollary 4.7 (`cor:everymember`, lines 313-320);
`theoremA_hCor47_of_supply`. -/
public theorem theoremA_hCor47_holds :
    ∀ u (hu : u ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) ∩
      (g34UnitGerm : Set (Fin 17 → ℂ))),
      wtr_WeilAlg (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)) :=
  theoremA_hCor47_of_supply g34Cor47Supply_holds

end HodgeLean.Foundations.Program.G34Native.TheoremAWitness
