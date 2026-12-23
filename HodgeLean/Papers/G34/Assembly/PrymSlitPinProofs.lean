module

public import HodgeLean.Papers.G34.Assembly.PrymSlitPinDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityAction

@[expose] public section

/-!
# The flat quadratic action at the choice-free slit datum (Leray chain D, unit F′2): proofs

`prymSlit_flat_action` is typed as the `flat_quadratic_action` field of `G34SlitComparisonPin` at
`prymSlitData`. Route: the body of
`MarkedFullBasePlaneStability.assembly_flat_operator_of_lattice_action_aux` with `A b := lcomp τ`,
where `τ, hτ, hadj` come from `exists_flat_prym_lattice_action`, and with the choice-free evaluation
law `actualPeriodDualComparison_periodEval` (unit F′1) in place of the evaluation law of
`integralAssembly`. The transport clause is first stated for an arbitrary lattice local system
(`vhs_lcomp_transport`), so that no transport of the actual periods is unfolded against
`b2b_dualLocalSystem`.

The variation field of `prymSlitData` is definitional: it stands in for `lem:gm`
(G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34PrymSlitDatum

open MarkedPrintedUnitSlit (point select)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "rootPrym" => MarkedPhiPoweredTransportSplit.rootData prymSlitData

set_option maxHeartbeats 400000 in
/-- Precomposition with a flat additive action of a lattice local system is flat for the local
system of its weight-one VHS (generic in the local system; the transport clause of the body of
`assembly_flat_operator_of_lattice_action_aux`, copied).
Source: `b2b_dualTransport_apply`. -/
theorem vhs_lcomp_transport (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (H.cFiber b)) (Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (τ : ∀ b, H.fiber b →+ H.fiber b)
    (hτ : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (l : H.fiber b),
      H.transport γ (τ b l) = τ c (H.transport γ l))
    {b c : boundary_punctured 17} (γ : Path.Homotopic.Quotient b c)
    (x : (b2b_vhs (Fin 17 → ℂ) H F Q h).L.fiber b) :
    (b2b_vhs (Fin 17 → ℂ) H F Q h).L.transport γ
        ((show Module.End ℚ (b2b_dual (H.fiber b)) from
          LinearMap.lcomp ℚ ℚ (τ b).toIntLinearMap) x) =
      (show Module.End ℚ (b2b_dual (H.fiber c)) from LinearMap.lcomp ℚ ℚ (τ c).toIntLinearMap)
        ((b2b_vhs (Fin 17 → ℂ) H F Q h).L.transport γ x) := by
  let T : ∀ b, Module.End ℚ ((b2b_vhs (Fin 17 → ℂ) H F Q h).L.fiber b) := fun b ↦
    show Module.End ℚ (b2b_dual (H.fiber b)) from LinearMap.lcomp ℚ ℚ (τ b).toIntLinearMap
  change (b2b_vhs (Fin 17 → ℂ) H F Q h).L.transport γ (T b x) =
    T c ((b2b_vhs (Fin 17 → ℂ) H F Q h).L.transport γ x)
  refine (b2b_dualTransport_apply H γ (T b x)).trans ?_
  refine Eq.trans ?_ (congrArg (T c) (b2b_dualTransport_apply H γ x)).symm
  apply LinearMap.ext
  intro l
  change (show b2b_dual (H.fiber b) from x) (τ b ((H.transport γ).symm l)) =
    (show b2b_dual (H.fiber b) from x) ((H.transport γ).symm (τ c l))
  congr 1
  rw [AddEquiv.eq_symm_apply, hτ, AddEquiv.apply_symm_apply]

set_option maxHeartbeats 400000 in
/-- The comparison `actualPeriodDualComparison` carries precomposition with an additive action
`τ` of the period fibre to the marked Prym action `W.J`, once `τ` is the period transpose of
`W.J` (the comparison clause of the body of `assembly_flat_operator_of_lattice_action_aux`,
with the choice-free evaluation law).
Source: `actualPeriodDualComparison_periodEval`, `abelianPeriodEquiv`, bijectivity of
`slitPrymMark`. -/
theorem actualPeriodDualComparison_lcomp (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) (τ : (ActualPeriods).fiber b →+ (ActualPeriods).fiber b)
    (hadj : ∀ (l : (ActualPeriods).fiber b) φ,
      b63g4_periodEval ((Family).fiber (select (point b hb))).X
          (MarkedFullBasePrymTransport.slitPrymMark hcoverActual hmonoActual walksActual b hb
            (τ l)) φ =
        b63g4_periodEval ((Family).fiber (select (point b hb))).X
          (MarkedFullBasePrymTransport.slitPrymMark hcoverActual hmonoActual walksActual b hb l)
          (((Family).fiber (select (point b hb))).W.J φ))
    (x : b2b_dual ((ActualPeriods).fiber b)) :
    MarkedActualRationalComparison.actualPeriodDualComparison b hb
        ((show Module.End ℚ (b2b_dual ((ActualPeriods).fiber b)) from
          LinearMap.lcomp ℚ ℚ τ.toIntLinearMap) x) =
      ((Family).fiber (select (point b hb))).W.J
        (MarkedActualRationalComparison.actualPeriodDualComparison b hb x) := by
  apply (abelianPeriodEquiv ((Family).fiber (select (point b hb))).X).injective
  apply AddMonoidHom.ext
  intro m
  obtain ⟨l, rfl⟩ :=
    (MarkedFullBasePrymTransport.slitPrymMark hcoverActual hmonoActual walksActual b hb).surjective m
  refine ((actualPeriodDualComparison_periodEval b hb _ l).trans
    (actualPeriodDualComparison_periodEval b hb x (τ l)).symm).trans ?_
  exact hadj l (MarkedActualRationalComparison.actualPeriodDualComparison b hb x)

set_option maxHeartbeats 400000 in
/-- The flat quadratic action at the choice-free slit datum: precomposition with the restricted
quadratic action of the Prym periods is flat, and the comparison carries it to the marked Prym
action. Typed as the `flat_quadratic_action` field of `G34SlitComparisonPin` at `prymSlitData`.
Source: G34 v1.5, §3 proof of Lemma 3.5 (`lem:constancy`) and Lemma 3.3 (checked against
source); `exists_flat_prym_lattice_action`, `vhs_lcomp_transport`,
`actualPeriodDualComparison_lcomp`. -/
theorem prymSlit_flat_action :
    ∃ A : ∀ b, Module.End ℚ ((rootPrym).variation.L.fiber b),
      (∀ {b d} (p : Path.Homotopic.Quotient b d) x,
        (rootPrym).variation.L.transport p (A b x) =
          A d ((rootPrym).variation.L.transport p x)) ∧
      ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        (rootPrym).compare b hb (A b x) =
          ((Family).fiber (markedRootPlumbingSelector markedRootPlumbingExponent
            ⟨_, (rootPrym).chart_mem b hb⟩)).W.J ((rootPrym).compare b hb x) := by
  obtain ⟨τ, -, hτ, hadj⟩ :=
    MarkedFullBasePlaneStability.exists_flat_prym_lattice_action hcoverActual hmonoActual walksActual
  refine ⟨fun b ↦ show Module.End ℚ (b2b_dual ((ActualPeriods).fiber b)) from
    LinearMap.lcomp ℚ ℚ (τ b).toIntLinearMap, fun p x ↦ ?_, fun b hb x ↦ ?_⟩
  · exact vhs_lcomp_transport (ActualPeriods) _ _ actual_t1_polarized_family τ hτ p x
  · exact actualPeriodDualComparison_lcomp b hb (τ b) (hadj b hb) x

#print axioms vhs_lcomp_transport
#print axioms actualPeriodDualComparison_lcomp
#print axioms prymSlit_flat_action

end HodgeLean.Papers.G34.G34PrymSlitDatum
