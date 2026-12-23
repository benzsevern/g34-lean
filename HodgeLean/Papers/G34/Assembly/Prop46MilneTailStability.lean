module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46MilneAction
public import HodgeLean.Papers.G34.Assembly.Prop46EigenDims
public import HodgeLean.Foundations.Program.G34Native.FactorActionTransport

/-! # Tail stability of the per-factor Milne action (h46 unit HF-4.4)

For `u` in Milne's group `g32p_lefschetz` of the actual marked Jacobian, the transported action
`act s u j.succ` on `H¹` of the `j`-th ordered complementary quotient commutes with the frame
action `frame.action s j` of any signed frame (the descended deck action of the frame's
generator). Hence it preserves every eigenspace of the frame action and the signed sum
`⨆ t ≠ t_j` of eigenspaces on which the frame's basis lives.

The proof is HF-4.1(b) (`factorAction_commute_of_intertwine`) with `TA := frame.action s j` and
`TJ` the complexified deck pullback of the generator: `hT` is `frame.deck_intertwines` after the
rescaling `normalizedProjection_one`, and `huT` is the commutation clause of Milne's group at the
deck homomorphism. Nothing unfolds the choice in `factorAction`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46.MilneTailStability

open Prop46 Prop46.MilneAction

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The rescaled tail projection pullback intertwines the frame action with the complexified
deck pullback of the frame's generator.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (`U` commutes with `ℚ[G]`),
TeX lines 304-305 of weil-qsqrt3-v1.5.tex (checked against source);
`SignedFrame.deck_intertwines`, `normalizedProjection_one`. -/
public theorem tailProjScaled_intertwines (frame : SignedFrame) (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) :
    (homPullback (milneTailProjScaled s j) 1).baseChange ℂ ∘ₗ frame.action s j =
      (homPullback (curveJacobianAlgebraicDeck (markedPrintedGeometricPrymFamily.cover s).C
          (markedPrintedGeometricPrymFamily.cover s).holomorphic_action
          (frame.generator j).val).hom 1).baseChange ℂ ∘ₗ
        (homPullback (milneTailProjScaled s j) 1).baseChange ℂ := by
  have hdeck := frame.deck_intertwines s j
  dsimp only at hdeck
  have hn := normalizedProjection_one (MarkedOccurrenceData.jac s) (markedComplementQuotient s j).Q
    (markedComplementQuotient s j).map.hom (milneScale s / milneTailDegree s j)
  unfold milneTailProjScaled
  rw [hn, LinearMap.smul_comp, LinearMap.comp_smul, hdeck]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- HF-4.4 (generic frame): the transported Milne action on the `j`-th tail factor commutes with the
frame action. Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (`U` commutes with
`ℚ[G]`, so it preserves each `H¹(Y′)` and its eigenspaces), TeX lines 304-305 of
weil-qsqrt3-v1.5.tex (checked against source); `factorAction_commute_of_intertwine`. -/
public theorem act_succ_comm_frame (frame : SignedFrame) (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    act s u j.succ ∘ₗ frame.action s j = frame.action s j ∘ₗ act s u j.succ := by
  rw [act_succ]
  refine MarkedCoupledTail.factorAction_commute_of_intertwine (markedMilneData s).pol
    (milneTailInc s j) ⟨milneTailProjScaled s j, milneTailProjScaled_isMonHom s j⟩
    (milneScale s) (milneScale_pos s) (factor_retract s j.succ)
    ((homPullback (curveJacobianAlgebraicDeck (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action
        (frame.generator j).val).hom 1).baseChange ℂ)
    (frame.action s j) (tailProjScaled_intertwines frame s j) hu ?_
  exact hu.2.1 _ (by infer_instance)

/-- The transported Milne action on the `j`-th tail factor, typed on `H¹` of the quotient itself
(`act s u j.succ` with its codomain read through `factor s j.succ = Q s j`).
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`Prop46.MilneAction.act`. -/
@[expose] public def tailAct (s : PrintedCoverIndex)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (j : Fin markedOrderedComplementCount) :
    Module.End ℂ (ℂ ⊗[ℚ] HQ (markedComplementQuotient s j).Q.X 1) :=
  act s u j.succ

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The transported Milne action on the `j`-th tail factor preserves every eigenspace of the
frame action.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`act_succ_comm_frame`. -/
public theorem act_succ_mapsTo_eigenspace (frame : SignedFrame) (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) (ev : ℂ) :
    ∀ x ∈ (frame.action s j).eigenspace ev,
      act s u j.succ x ∈ (frame.action s j).eigenspace ev := by
  intro x hx
  have h := act_succ_comm_frame frame s j hu
  change tailAct s u j ∘ₗ frame.action s j = frame.action s j ∘ₗ tailAct s u j at h
  change tailAct s u j x ∈ _
  refine Module.End.mem_eigenspace_iff.mpr ?_
  rw [← LinearMap.comp_apply (frame.action s j), ← h, LinearMap.comp_apply,
    Module.End.mem_eigenspace_iff.mp hx, map_smul]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The transported Milne action on the `j`-th tail factor preserves the signed sum of frame
eigenspaces `⨆ t ≠ t_j` on which the frame's basis lives.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Spaces, classes and degrees and
Step 2 (checked against source); `act_succ_mapsTo_eigenspace`. -/
public theorem act_succ_mapsTo_signedSum (frame : SignedFrame) (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    ∀ x ∈ (⨆ t : {t : (ZMod (order(j)))ˣ // t.val ≠
          (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
        (frame.action s j).eigenspace (frame.root j ^ (t.val.val).val)),
      act s u j.succ x ∈ (⨆ t : {t : (ZMod (order(j)))ˣ // t.val ≠
          (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
        (frame.action s j).eigenspace (frame.root j ^ (t.val.val).val)) := by
  intro x hx
  have hle : (⨆ t : {t : (ZMod (order(j)))ˣ // t.val ≠
          (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
        (frame.action s j).eigenspace (frame.root j ^ (t.val.val).val)) ≤
      (⨆ t : {t : (ZMod (order(j)))ˣ // t.val ≠
          (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
        (frame.action s j).eigenspace (frame.root j ^ (t.val.val).val)).comap
        (act s u j.succ) := by
    refine iSup_le fun t y hy => ?_
    exact Submodule.mem_iSup_of_mem t (act_succ_mapsTo_eigenspace frame s j hu _ y hy)
  exact hle hx

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- HF-4.4: for `u` in Milne's group of the actual marked Jacobian, the transported action on the
`j`-th tail factor commutes with the action of the canonical signed frame; hence it preserves
each eigenspace `eigenspace (action s j) (root j ^ t)` and the signed sum `⨆ t ≠ t_j`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (`U` commutes with `ℚ[G]`),
TeX lines 304-305 of weil-qsqrt3-v1.5.tex (checked against source);
`act_succ_comm_frame`, `act_succ_mapsTo_eigenspace`, `act_succ_mapsTo_signedSum`. -/
public theorem canonical_tail_stable (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    act s u j.succ ∘ₗ canonicalSignedFrame.action s j =
        canonicalSignedFrame.action s j ∘ₗ act s u j.succ ∧
      (∀ t : ℕ, ∀ x ∈ (canonicalSignedFrame.action s j).eigenspace
          (canonicalSignedFrame.root j ^ t),
        act s u j.succ x ∈ (canonicalSignedFrame.action s j).eigenspace
          (canonicalSignedFrame.root j ^ t)) ∧
      (∀ x ∈ (⨆ t : {t : (ZMod (order(j)))ˣ // t.val ≠
            (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
          (canonicalSignedFrame.action s j).eigenspace
            (canonicalSignedFrame.root j ^ (t.val.val).val)),
        act s u j.succ x ∈ (⨆ t : {t : (ZMod (order(j)))ˣ // t.val ≠
            (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
          (canonicalSignedFrame.action s j).eigenspace
            (canonicalSignedFrame.root j ^ (t.val.val).val))) :=
  ⟨act_succ_comm_frame canonicalSignedFrame s j hu,
    fun t => act_succ_mapsTo_eigenspace canonicalSignedFrame s j hu _,
    act_succ_mapsTo_signedSum canonicalSignedFrame s j hu⟩

end Prop46.MilneTailStability

#print axioms Prop46.MilneTailStability.tailProjScaled_intertwines
#print axioms Prop46.MilneTailStability.act_succ_comm_frame
#print axioms Prop46.MilneTailStability.act_succ_mapsTo_eigenspace
#print axioms Prop46.MilneTailStability.act_succ_mapsTo_signedSum
#print axioms Prop46.MilneTailStability.canonical_tail_stable

end HodgeLean.Foundations.Program.G34Native
