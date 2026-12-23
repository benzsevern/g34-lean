module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimOrdinaryChartDefs
public import HodgeLean.Foundations.Program.G34Native.G34O1Theta

import HodgeLean.Foundations.Program.G34Native.Assembly.G34NativeWitnessUnits

/-! # Body for the C1.3 native witness at a centre

Assemble B4's inputs on the coefficient open at the given period. -/

@[expose] public noncomputable section

open CategoryTheory HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.G34CTrimNativeWitnessProofs

open G34PaperHmwc G34RetainedCubic

/-- Proofs for the C1.3 native witness at a centre. Use `cTrimThetaAdapted_of_retainedFrames` on the frames and
comparisons from U8. Its index comes from the selected frame, and the O1.4 route uses
`g34RetainedSections_analytify_eq_graphBasis` for the section values. -/
theorem cTrimNativeWitness_nonempty_aux {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n)
    (b : wtr_Domain 4) : Nonempty (CTrimNativeWitness D b) := by
  obtain ⟨d, k, hDegree⟩ := markedFibres_retainedDegreeData hn D b
  obtain ⟨C⟩ := retainedCubic_nativeCoefficientChart n hDegree
  obtain ⟨flatChart⟩ := retainedCubic_nativeFlatChart hDegree C
  choose F hPolarised hBase hFrame using fun w : C.W ↦
    markedFibres_reframeAtChart D (b := b) w.val
  let δ (w : C.W) := eqToIso (hBase w) ≪≫ D.objIso w.val.val
  obtain ⟨e, _, hAdapted⟩ :=
    G34O1Theta.cTrimThetaAdapted_of_retainedFrames (b := b) D C.W F hPolarised δ hFrame
  exact ⟨{
    d := d
    k := k
    W₀ := C.W
    R := ℂ
    R₀ := C.R₀
    a₀ := C.a₀
    q := fun _ ↦ AlgHom.id ℂ ℂ
    q₀ := C.q₀
    w₀ := C.w₀
    centre := C.centre
    A₃ := C.pivots
    i := C.i
    flatChart := flatChart
    F := F
    polarised := hPolarised
    δ := δ
    label := fun w j ↦ markedFibres_retainedLabel D (b := b) w.val (F w)
      (hPolarised w) (hBase w) j
    marks := C.marks
    frame := hFrame
    holomorphic := C.holomorphic
    e := e
    adapted := hAdapted }⟩

#print axioms cTrimNativeWitness_nonempty_aux

end HodgeLean.Foundations.Program.G34Native.G34CTrimNativeWitnessProofs
