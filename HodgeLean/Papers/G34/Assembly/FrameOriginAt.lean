module

public import HodgeLean.Papers.G34.Assembly.FrameOriginGeo
public import HodgeLean.Papers.G34.Assembly.ActualFrameAt

@[expose] public section

/-!
# Frame origin at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, R4 part 1 at `Φ`)

Unit R4 part 1 (`FrameOriginLeray.lean`) restated for a variable flat isomorphism `Φ`: unit G5e's
generic `G34FrameOriginGeo.frame_origin_eq_limit_of_nilpotent` applied at `PinAt Φ`,
`curvePeriodMarksAt Φ`, `jointAppendixCellsAt Φ`, with the unipotence
`G34ActualFrameAt.slit_monodromy_isNilpotent_at Φ`.

At `Φ := prymFlatIsoLeray` this is R4's Leray statement (checks module `TopOfOpenAtChecks.lean`).

Scope: claimed, this statement for every flat `Φ`. Not claimed: the existence of chain C's
`gmFlatIso` (unit W3).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open Filter Topology
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Papers.G34.G34ActualS2At

set_option quotPrecheck false in
local notation "RootAt" Φ =>
  MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ).data
local notation "root" => hp_embed QuadraticAlgebra.omega

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Frame origin at `PinAt Φ`** (U5a at `PinAt Φ`, `jointAppendixCellsAt Φ`): if `τ` has analytic
coordinates on the open `W ∋ 0`, is independent at `0`, and spans the untwisted `F¹` plane meet the
`root`-eigenspace at every covered point of `W`, then the span of `τ · 0` is the limit pullback of
`jointAppendixCellsAt Φ` carried by its left embedding. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`),
§8.2, Lemma 8.3, read with §8.1 Lemma 8.1 first clause (l.467–469, checked against source), §8.1
Lemma 8.2 and Appendix A (unipotence, R3 at `Φ`); Schmid, Invent. Math. 22 (1973), (4.12) (citation
not checked against the text); `G34FrameOriginGeo.frame_origin_eq_limit_of_nilpotent`,
`G34ActualFrameAt.slit_monodromy_isNilpotent_at`. -/
theorem frame_origin_eq_limit_at
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (h0 : (0 : Fin 17 → ℂ) ∈ W)
    (τ : Fin 4 → (Fin 17 → ℂ) → (RootAt Φ).variation.L.cFiber
      (boundary_cover 17 (fun _ : Fin 17 ↦ (RootAt Φ).reference)))
    (hτ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) W)
    (hli : LinearIndependent ℂ (fun i ↦ τ i 0))
    (hspan : ∀ z, (boundary_cover 17 z).val ∈ W →
      Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
        boundary_untwisted (RootAt Φ).variation (fun _ : Fin 17 ↦ (RootAt Φ).reference) z 1 ⊓
          Module.End.eigenspace (marked_diagonal_operator (RootAt Φ)) root) :
    Submodule.span ℂ (Set.range fun i ↦ τ i 0) =
      (G34PinCellsAt.jointAppendixCellsAt Φ).limitPullback.map
        (G34PinCellsAt.jointAppendixCellsAt Φ).leftEmbed :=
  G34FrameOriginGeo.frame_origin_eq_limit_of_nilpotent (G34ActualPinsGeo.pinTransfer
    G34PrymSlitDatum.prymSlitPin Φ) (G34PinCellsAt.curvePeriodMarksAt Φ)
    (G34PinCellsAt.jointAppendixCellsAt Φ) (G34ActualFrameAt.slit_monodromy_isNilpotent_at Φ)
    W hW h0 τ hτ hli hspan

end HodgeLean.Papers.G34.G34ActualS2At

#print axioms HodgeLean.Papers.G34.G34ActualS2At.frame_origin_eq_limit_at
