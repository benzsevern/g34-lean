module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianPointPush
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cPeriods
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiBasisCycles
import HodgeLean.Foundations.Program.ComponentTransportNormalizedPathWord
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionChecks


@[expose] public section

noncomputable section

/-! Implication from an equivariant compact lift to pullback on closed-loop periods,
and the representative for the vector readings at inverse point-push slots. -/

open AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.RealDefs Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceFactorMark

open MarkedReferencePrymMotion (factorMark)
open MarkedReferenceMeridianGeometry (meridianParameters point_push_meridian_parameters)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

local notation "Geo" => markedPrintedGeometricPrymFamily
set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "V" => Fin 6 → ParabolicK
local notation "I" => Fin 4 ⊕ Fin 4

-- choice-def: The loop period uses the same chosen comparison equivalence as retainedCoverPeriodMark.
/-- The integral period of a continuous closed loop uses its actual singular class.
Source: `b6m_period_comparison` and `loopCycle`. -/
def closedPeriod (C : GaloisCurveCover PrintedReflectionGroup 20)
    (loop : C(UnitAddCircle, C.C)) : b3_periodLattice ℂ C.C :=
  (b6m_period_comparison C.C).choose
    (((SingularChainComplex ℤ (TopCat.of C.C)).sc 1).moduleCatHomologyClass (loopCycle ℤ loop))

/-- The scaled projector applied to the integral period of a closed lift.
Source: `closedPeriod`, `projectorLift` and `CurveFactorData.toCellularCharacters_apply`. -/
def projectedClosedPeriod (a : PrintedCoverIndex) (loop : C(UnitAddCircle, ((Geo).cover a).C)) :
    ((Geo).factor a).lattice ((Geo).cover a) :=
  let B := (Geo).factor a
  projectorLift (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    (closedPeriod ((Geo).cover a) loop)

set_option maxHeartbeats 400000 in
/-- The saturated marking carries the projected period of a closed loop to the
projected period of its image under the same compact homeomorphism.
Source: `retainedCoverPeriodMark`, `periodGroupEnd` and `b6m_homologyMap_loopCycle`. -/
theorem factorMark_closedPeriod {a b : PrintedCoverIndex}
    (E : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (loop : C(UnitAddCircle, ((Geo).cover a).C)) :
    factorMark E hE (projectedClosedPeriod a loop) =
      projectedClosedPeriod b ((⟨E, E.continuous⟩ :
        C(((Geo).cover a).C, ((Geo).cover b).C)).comp loop) := by
  let CA := (Geo).cover a
  let CB := (Geo).cover b
  let m := retainedCoverPeriodMark (C := CA) (D := CB) E
  let target := (⟨E, E.continuous⟩ : C(CA.C, CB.C)).comp loop
  let PA := (b6m_period_comparison CA.C).choose
  let PB := (b6m_period_comparison CB.C).choose
  let z : b6m_H1 CA.C :=
    ((SingularChainComplex ℤ (TopCat.of CA.C)).sc 1).moduleCatHomologyClass (loopCycle ℤ loop)
  have hn : m (closedPeriod CA loop) = closedPeriod CB target := by
    change PB (b6m_H1Equiv E (PA.symm (PA z))) = closedPeriod CB target
    rw [PA.symm_apply_apply]
    exact congrArg (fun w : b6m_H1 CB.C ↦ PB w)
      (b6m_homologyMap_loopCycle ⟨E, E.continuous⟩ loop)
  let aCoeff := ((Geo).factor a).coefficient
  let bCoeff := ((Geo).factor b).coefficient
  have hc : aCoeff = bCoeff :=
    ((Geo).coefficient_fixed a).trans ((Geo).coefficient_fixed b).symm
  let A := b4_groupEnd ℂ (C := CA.C) aCoeff
  let B := b4_groupEnd ℂ (C := CB.C) bCoeff
  have hm : m (A (closedPeriod CA loop)) =
      b4_groupEnd ℂ (C := CB.C) aCoeff (m (closedPeriod CA loop)) :=
    MarkedReferencePrymMotion.periodGroupEnd (C := CA) (D := CB) E hE aCoeff _
  have hb : b4_groupEnd ℂ (C := CB.C) aCoeff (m (closedPeriod CA loop)) =
      B (m (closedPeriod CA loop)) :=
    congrArg (fun c ↦ b4_groupEnd ℂ (C := CB.C) c (m (closedPeriod CA loop))) hc
  exact Subtype.ext (hm.trans (hb.trans (congrArg (fun p ↦ B p) hn)))

/-- Pullback by the conjugated period map, expressed in the two character frames.
Source: the two evaluation laws supplied by `MarkedReferencePrymMotion.transport_apply`. -/
theorem compact_lift_character_pullback {X Y L M : Type*}
    (c : Y ≃ X) (T : Y → Y) (m : L ≃ M) (mark : M → M)
    (χ₀ : X → L → ℚ) (χ₁ : Y → M → ℚ)
    (hc : ∀ y l, χ₀ (c y) l = χ₁ y (m l))
    (hT : ∀ y k, χ₁ (T y) k = χ₁ y (mark k))
    (x : X) (l : L) :
    χ₀ (c (T (c.symm x))) l = χ₀ x (m.symm (mark (m l))) := by
  have h := hc (c.symm x) (m.symm (mark (m l)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact (hc (T (c.symm x)) l).trans ((hT (c.symm x) (m l)).trans h.symm)

set_option maxHeartbeats 400000 in
/-- A supported endpoint fixing the branch labels induces an injective based map.
Source: G34 v1.5 §8.1, Twists and their logarithms (i), and fundamental-group functoriality. -/
theorem supported_endpoint_injective (c : ℂ) (r : ℝ × ℝ) (n : ℕ)
    (hfix : ∀ t : Fin 20, MarkedFullBaseMeridianMotion.supportedMotion c r n 1
      (MarkedFullBaseChart.position referenceParameter t : OnePoint ℂ) =
      (MarkedFullBaseChart.position referenceParameter t : OnePoint ℂ)) :
    Function.Injective (FundamentalGroup.mapOfEq
      (MarkedFullBaseMeridianMotion.supportedEndpoint c r n hfix)
      (show MarkedFullBaseMeridianMotion.supportedEndpoint c r n hfix
        (centreInfinity referenceParameter) = centreInfinity referenceParameter from rfl)) := by
  let e := MarkedFullBaseMeridianMotion.supportedMotion c r n 1
  let S := (centreCover referenceParameter).puncturedBase
  let f : C(S, S) := MarkedFullBaseMeridianMotion.supportedEndpoint c r n hfix
  have mem (y : S) : e.symm y.val ∈ S := by
    rintro ⟨t, ht⟩
    rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) t] at ht
    have hy := (hfix t).symm.trans ((congrArg e ht).trans (e.apply_symm_apply y.val))
    exact y.property ⟨t,
      (congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) t).trans hy⟩
  let g : C(S, S) := ⟨fun y ↦ ⟨e.symm y.val, mem y⟩,
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk mem⟩
  let y := centreInfinity referenceParameter
  have hf : f y = y := rfl
  have hgf (z : S) : g (f z) = z := Subtype.ext (e.symm_apply_apply z.val)
  have hg : g y = y := (congrArg g hf).symm.trans (hgf y)
  change Function.Injective (FundamentalGroup.mapOfEq f hf)
  apply Function.LeftInverse.injective (g := FundamentalGroup.mapOfEq g hg)
  intro q
  exact (rtc_mapOfEq_comp f g (ContinuousMap.id S) hf hg rfl
    (fun z ↦ (hgf z).symm) q).symm.trans
    (rtc_mapOfEq_id (ContinuousMap.id S) rfl (fun _ ↦ rfl) q)

set_option maxHeartbeats 400000 in
/-- The signed meridian parameters give a representative whose full vector at
each slot reads the cocycle at every preimage of that slot.
Source: `printed_interval_cycle_displacement`, `point_push_cocycle_on_lasso`
and `point_push_meridian_parameters`. -/
theorem point_push_preimage_slots
    (j : Fin 17) (i : I)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v)
    (hval : ∀ t, u (poweredAppendixClasses t) =
      pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t) :
    ∃ p : pc_Z printedParabolicTuple, p.val = meridianParameters j i ∧
      ∀ t (q : Π), referenceMeridianEndpoint j q = poweredAppendixClasses t →
        pc_c printedParabolicTuple p.val t = u q := by
  obtain ⟨hinc, -⟩ := printed_interval_cycle_displacement j i
  have hm : meridianParameters j i ∈ pc_Z printedParabolicTuple :=
    (pc_Z printedParabolicTuple).sub_mem (printedParabolicParameters_mem i)
      ((pc_Z printedParabolicTuple).smul_mem _ hinc)
  refine ⟨⟨_, hm⟩, rfl, fun t q hq ↦ ?_⟩
  obtain ⟨q', hq', hread⟩ := point_push_cocycle_on_lasso j t ρ u hu _ rfl
  have hinj : Function.Injective (referenceMeridianEndpoint j) := by
    let c := MarkedFullBaseMeridianMotion.centre j
    let r := MarkedFullBaseMeridianMotion.radii j
    let b := MarkedFullBaseTransportedSlits.horizontalReferenceMeridian j
    have hfix (t : Fin 20) :
        MarkedFullBaseMeridianMotion.supportedMotion c r (markedRootPlumbingExponent j) 1
            (MarkedFullBaseChart.position referenceParameter t : OnePoint ℂ) =
          (MarkedFullBaseChart.position referenceParameter t : OnePoint ℂ) :=
      (MarkedFullBaseMeridianMotion.track j 1 t).trans
        (congrArg (fun v ↦ (MarkedFullBaseChart.position v t : OnePoint ℂ)) b.target)
    exact supported_endpoint_injective c r (markedRootPlumbingExponent j) hfix
  rw [hinj (hq.trans hq'.symm)]
  exact (hread.trans (point_push_meridian_parameters j i ρ u hu hρ hval t)).symm

#print axioms closedPeriod
#print axioms projectedClosedPeriod
#print axioms factorMark_closedPeriod
#print axioms compact_lift_character_pullback
#print axioms point_push_preimage_slots

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceFactorMark
