module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGaussManinTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometryDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedE4TransportBridgeProofs
import HodgeLean.Foundations.Program.G34Native.MarkedE4TransportMotion
import all HodgeLean.Foundations.Program.G34Native.RetainedCoverComparisonProofs

/-! Implication from the compact extension of the supported sweep to the E4 Q-M
action on the retained loops in the reference fibre. -/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

open MarkedFullBaseGlobalSheet (centreCover referenceParameter)
open MarkedReferenceMeridianGeometry (CompactLift liftedSweep liftedSweep_zero)
open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBasePeriods)

local notation "Dref" => centreCover referenceParameter
local notation "S" => GaloisCurveCover.puncturedSurface Dref
local notation "loopAt" j => boundary_loop (fun _ ↦ markedRootPlumbingReference) j

namespace MarkedE4TransportBridge

set_option maxHeartbeats 400000 in
/-- Extend the prescribed punctured lift over the filled reference curve over
a representative of the same powered meridian.
Source: G34 v1.5, §8.1, Lemma 8.2 (checked against source), and the proper finite-fibre cylinder extension. -/
public theorem filled_lift (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) :
    ∃ (p : Path referenceParameter referenceParameter) (M : C(unitInterval × (Dref).C, F.Total)),
      p.Homotopic (loopAt j) ∧ (∀ t x, F.projection (M (t, x)) = p t) ∧
        ∀ (t : unitInterval) (z : S), M (t, z.val) = (liftedSweep F hF j (t, z)).val :=
  MarkedE4TransportBridgeProofs.filled_lift_aux F hF j

example (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) :
    ∃ p : Path referenceParameter referenceParameter, p.Homotopic (loopAt (5 : Fin 17)) := by
  obtain ⟨p, _, hp, _, _⟩ := filled_lift F hF 5
  exact ⟨p, hp⟩

#print axioms filled_lift

private theorem cylinder_slice_eq_of_dense {C X : Type} [TopologicalSpace C] [TopologicalSpace X]
    [T2Space X] {S₀ : Set C} (hd : DenseRange (Subtype.val : S₀ → C))
    (M : C(unitInterval × C, X)) (t : unitInterval) (e : C(C, X))
    (h : ∀ z : S₀, M (t, z.val) = e z.val) (x : C) :
    M (t, x) = e x :=
  congrFun (hd.equalizer (M.continuous.comp (continuous_const.prodMk continuous_id))
    e.continuous (funext h)) x

set_option maxHeartbeats 400000 in
private theorem compact_sweep (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) (E : CompactLift F hF j) :
    ∃ (p : Path referenceParameter referenceParameter) (M : C(unitInterval × (Dref).C, F.Total)),
      p.Homotopic (loopAt j) ∧ (∀ t x, F.projection (M (t, x)) = p t) ∧
        (∀ x, M (0, x) = (F.fibre referenceParameter x).val) ∧
        ∀ x, M (1, x) = (F.fibre referenceParameter (E.val x)).val := by
  obtain ⟨p, M, hp, hbase, hM⟩ := filled_lift F hF j
  have ⟨_, hdense, _⟩ := retainedCover_puncturedInclusion Dref
  let a : C((Dref).C, F.Total) :=
    ⟨fun x ↦ (F.fibre referenceParameter x).val,
      continuous_subtype_val.comp (F.fibre referenceParameter).continuous⟩
  let b : C((Dref).C, F.Total) :=
    a.comp ⟨E.val, E.val.continuous⟩
  have h₀ (z : S) : M (0, z.val) = a z.val :=
    (hM 0 z).trans (congrArg Subtype.val (liftedSweep_zero F hF j z))
  have h₁ (z : S) : M (1, z.val) = b z.val :=
    (hM 1 z).trans (E.property.1 z).symm
  exact ⟨p, M, hp, hbase,
    cylinder_slice_eq_of_dense hdense M 0 a h₀, cylinder_slice_eq_of_dense hdense M 1 b h₁⟩

end MarkedE4TransportBridge

section

variable (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "F" => printedCommonWindowFamily hcover hmono

set_option maxHeartbeats 400000 in
/-- Compare chart and supported-sweep continuation on compact integral homology
for each powered reference meridian.
Source: G34 v1.5, §8.1 Lemmas 8.1–8.2 (checked against source), and homotopy invariance of singular homology. -/
public theorem g34_e4_fullBase_transport_eq_compactLift
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) (E : CompactLift F hF j) :
    b6m_H1Equiv (compactMove F walks (Path.Homotopic.Quotient.mk (loopAt j))) =
      b6m_H1Equiv E.val := by
  obtain ⟨p, M, hp, hproj, h₀, h₁⟩ := MarkedE4TransportBridge.compact_sweep F hF j E
  let q := Path.Homotopic.Quotient.mk (loopAt j)
  have hw : pathClass (selectedWalk walks q) = Path.Homotopic.Quotient.mk p :=
    (selectedWalk_path walks q).trans (Quotient.sound hp).symm
  have h := MarkedE4TransportMotion.fibreMove_eq_of_motion
    (MarkedFullBaseGaussManinTransport.cover_products F) p (selectedWalk walks q) hw ((F).fibre referenceParameter)
    (E.val.trans ((F).fibre referenceParameter)) M hproj h₀ h₁
  rw [← b6m_H1Equiv_trans_aux] at h
  apply LinearEquiv.ext
  intro z
  apply (b6m_H1Equiv ((F).fibre referenceParameter)).injective
  let u := (F).fibre referenceParameter
  let w := fibreMove (selectedWalk walks q)
  change b6m_H1Equiv u (b6m_H1Equiv ((u.trans w).trans u.symm) z) =
    b6m_H1Equiv u (b6m_H1Equiv E.val z)
  rw [← b6m_H1Equiv_trans_aux (u.trans w) u.symm, ← b6m_H1Equiv_symm_aux u,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, ← b6m_H1Equiv_trans_aux u w]
  exact DFunLike.congr_fun h z

set_option maxHeartbeats 400000 in
/-- The period-lattice action on the powered meridian is the supported-sweep
compact lift in canonical period coordinates.
Source: G34 v1.5, §8.1 Lemmas 8.1–8.2 (checked against source), and the canonical period marking. -/
public theorem g34_e4_fullBase_period_transport_eq_compactLift
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) (E : CompactLift F hF j)
    (x : b3_periodLattice ℂ (Dref).C) :
    (fullBasePeriods hcover hmono walks).transport (Path.Homotopic.Quotient.mk (loopAt j)) x =
      CommonPrymVariation.periodMark Dref
        (b6m_H1Equiv E.val ((CommonPrymVariation.periodMark Dref).symm x)) := by
  change CommonPrymVariation.periodMark Dref
    (b6m_H1Equiv (compactMove F walks (Path.Homotopic.Quotient.mk (loopAt j)))
      ((CommonPrymVariation.periodMark Dref).symm x)) = _
  rw [g34_e4_fullBase_transport_eq_compactLift hcover hmono walks hF j E]

end

#print axioms g34_e4_fullBase_transport_eq_compactLift
#print axioms g34_e4_fullBase_period_transport_eq_compactLift

end HodgeLean.Foundations.Program.G34Native
