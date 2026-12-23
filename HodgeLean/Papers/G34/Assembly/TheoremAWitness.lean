module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46Schoen

/-!
# Theorem A witness: the `hCor47` half (unit U4)

* `G34Cor47Supply`: the six inputs behind `g34_top_hCor47_of_markedSchoen`, as one
  conjunction of the named propositions of `Prop46SchoenDefs` and `Prop46HFixed`:
  `MarkedComplementCoords`, `MarkedSchoenInput`,
  `SchoenKunnethPairing`, `SchoenFactorTailPairing`, `SchoenSignedComponent` and
  `PulledCoupledInvariant canonicalSignedFrame markedMilneData`. None of them
  restates `hCor47`.
* `theoremA_hCor47_of_supply`: the text of the hypothesis `hCor47` of
  `G34TopOfOpenUnread.g34_actual_theoremA_of_open''` from the supply, by one application of
  `g34_top_hCor47_of_markedSchoen`.

The consumer is the joint witness `theoremAOpenBinders_witness`.
Implication from the listed inputs; `TheoremAWitnessFinal` supplies them. -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.TheoremAWitness

open HodgeLean.Papers.G34

/-- The six inputs behind `hCor47`, supplied in `TheoremAWitnessFinal`: the coordinate unit F0, the marked Schoen input,
the Step 3 units P-1 and P-2, the P-3 content, and Milne invariance at the canonical signed
frame. Each conjunct is a named proposition; none mentions `wtr_WeilAlg` or the slit patch.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6 (`prop:supply`), Steps 1–3,
Lemma 4.4 (`lem:schoen`) and Corollary 4.7 (`cor:everymember`). -/
@[expose] public def G34Cor47Supply : Prop :=
  Prop46.MarkedComplementCoords ∧ Prop46.MarkedSchoenInput ∧ Prop46.SchoenKunnethPairing ∧
    Prop46.SchoenFactorTailPairing ∧ Prop46.SchoenSignedComponent ∧
    Prop46.PulledCoupledInvariant Prop46.canonicalSignedFrame Prop46.markedMilneData

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The text of the hypothesis `hCor47` of `G34TopOfOpenUnread.g34_actual_theoremA_of_open''`
(the Weil property on every Prym fibre over the retained slit patch meeting the unit germ) from
`G34Cor47Supply`: one application of `g34_top_hCor47_of_markedSchoen`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6 (`prop:supply`) and
Corollary 4.7 (`cor:everymember`); `g34_top_hCor47_of_markedSchoen`. -/
public theorem theoremA_hCor47_of_supply (h : G34Cor47Supply) :
    ∀ u (hu : u ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) ∩
      (g34UnitGerm : Set (Fin 17 → ℂ))),
      wtr_WeilAlg (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)) :=
  g34_top_hCor47_of_markedSchoen h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

#print axioms theoremA_hCor47_of_supply

end HodgeLean.Foundations.Program.G34Native.TheoremAWitness
