module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianColumnProofs

/-! Implication from the actual compact meridian lift and explicit Appendix cells
to the signed coordinate column required by the reference braid readout.
Scope is the based reference fibre at the standard radius. -/

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open Topology HodgeLean.Foundations.Library.Hurwitz
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianColumn

open HodgeLean.Foundations.Program HodgeLean.Foundations.WeilHermitian
open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedReferencePrymEndpoint (boundaryAnchor comparison index MatchingMonodromy endpointLift)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open MarkedReferenceAppendixCells (AppendixCells appendixBasepoint referenceMove referenceClassEquiv)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint)

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "I" => (Fin 4 ⊕ Fin 4)
local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "P" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "Cref" => centreCover referenceParameter
local notation "Geo" => markedPrintedGeometricPrymFamily

set_option maxHeartbeats 400000 in
/-- The based meridian map is injective by restriction of the inverse supported motion.
Source: Mathlib fundamental group functoriality, in the form `b65r_mapOfEq_leftInverse`. -/
theorem reference_meridian_endpoint_injective (j : Fin 17) :
    Function.Injective (referenceMeridianEndpoint j) :=
  MarkedReferenceMeridianColumnProofs.reference_meridian_endpoint_injective_aux j

set_option maxHeartbeats 400000 in
/-- The inverse compact lift in the comparison marking preserves the Appendix sheet.
Projection of the rebased lift represents the based point-push preimage.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(√−3) (G34 v1.5), Lemma 8.1 (checked against source);
`printed_reference_surface_move` and `liftedSweep_projects` specify the covering maps. -/
theorem reference_meridian_based_pullback
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (D : Data) (h : MatchingMonodromy D)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : AppendixCells) (j : Fin 17)
    (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j) :
    ∃ (hc : Cref = (Geo).cover (index D))
      (Ψ : (C₀).puncturedSurface ≃ₜ (Cref).puncturedSurface)
      (E : (Cref).puncturedSurface ≃ₜ (Cref).puncturedSurface),
      (∀ z, cast (congrArg (fun C : GaloisCurveCover PrintedReflectionGroup 20 ↦ C.C) hc) (Ψ z).val = (endpointLift D h).val z.val) ∧
      (∀ z, (Cref).puncturedMap (Ψ z) = referenceMove ((C₀).puncturedMap z)) ∧
      (∀ (g : PrintedReflectionGroup) z, Ψ (g • z) = g • Ψ z) ∧
      (∀ z, (E z).val = L.val z.val) ∧
      let e := Ψ.trans (E.symm.trans Ψ.symm)
      ∃ hs : e (A.sheet : (C₀).puncturedSurface) = A.sheet,
        ∀ (γ : Π) (lift : Path (A.sheet : (C₀).puncturedSurface) A.sheet),
          let project := FundamentalGroup.mapOfEq
            ⟨(C₀).puncturedMap,
              (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.continuous⟩ A.sheet.property
          let c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lift)
          project c = referenceClassEquiv γ →
          ∃ q : Π, referenceMeridianEndpoint j q = γ ∧
            project (FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ hs c) = referenceClassEquiv q :=
  MarkedReferenceMeridianColumnProofs.reference_meridian_based_pullback_aux hcover hmono hP D h hr href A j L

set_option maxHeartbeats 400000 in
/-- The compact transport of an Appendix basis vector reads the signed meridian parameters.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(√−3) (G34 v1.5), Lemmas 8.1 and 8.2 and Appendix A (checked against source);
`appendix_cells_slot_reading` pairs the columns with closed cellular classes. -/
theorem reference_meridian_column
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (D : Data) (h : MatchingMonodromy D)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j) (i : I)
    (m : pc_Z printedParabolicTuple)
    (hm : m.val = MarkedReferenceMeridianGeometry.meridianParameters j i) :
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
          ((A.coordinatesOf hv he ht).restrictScalars ℚ))
        (comparison D h
          ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
            (atAnchor D hr href L).val (atAnchor D hr href L).property)
          ((comparison D h).symm
          ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
          ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
        printedParabolicBasis.equivFun (Submodule.Quotient.mk m) :=
  MarkedReferenceMeridianColumnProofs.reference_meridian_column_aux hcover hmono hP D h hr href A hv he ht j L i m hm

example (j : Fin 17) (q : Π) (hq : referenceMeridianEndpoint j q = 1) : q = 1 :=
  reference_meridian_endpoint_injective j (hq.trans (map_one _).symm)

#print axioms reference_meridian_endpoint_injective
#print axioms reference_meridian_based_pullback
#print axioms reference_meridian_column

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianColumn
