module
-- shake: keep-all

public import HodgeLean.Foundations.Program.AtlasPeriodTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparisonDefs

/-! Implication from the general atlas-transport layer (`AtlasPeriodTransport`) to its G34
instance: the transport of `fullBasePeriods`, built from `compactMove`, agrees with the atlas
transport of every chart atlas of the printed common-window family, on every class and, inside a
simply connected window, with the flat transport `flatTransport` that `flatSection` and
`HasLocalPeriodKernelMatrices` use. For the Ehresmann atlas of a holomorphic total space over a
window this is the Gauss–Manin transport; the total space itself is not claimed
here. -/

public section

noncomputable section

open scoped TensorProduct
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open HodgeLean.Foundations.Program.AtlasPeriodTransport

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGaussManinTransport

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBasePeriods)

local notation "D" => MarkedFullBaseGlobalSheet.centreCover

/-- The local products of a topological cover family are compact product charts.
Source: `TopologicalCoverFamily.local_product`; Hatcher, *Algebraic Topology*, §4.2. -/
theorem cover_products (F : TopologicalCoverFamily D) : HasOpenProducts F.projection := by
  intro b
  obtain ⟨U, e, hU, hb, hs, ht, hbase⟩ := F.local_product b
  refine ⟨U, (D b).C, inferInstance, inferInstance, hU, hb, ?_⟩
  let target := (Homeomorph.setCongr ht).trans
    ((Homeomorph.Set.prod U (Set.univ : Set (D b).C)).trans
      ((Homeomorph.refl U).prodCongr (Homeomorph.Set.univ (D b).C)))
  refine ⟨⟨((Homeomorph.setCongr hs.symm).trans e.toHomeomorphSourceTarget).trans target, ?_⟩⟩
  intro x
  exact hbase x.val (hs.symm ▸ x.property)

example (F : TopologicalCoverFamily D) : HasOpenProducts F.projection := cover_products F

/-- `compactMove` is a chart-walk move: along each class it is the conjugate of the selected walk.
Source: `compactMove`, `selectedWalk_path`. -/
theorem compactMove_isChartWalkMove (F : TopologicalCoverFamily D)
    (walks : HasWalks (compactDeck F)) :
    IsChartWalkMove D (fun b ↦ F.fibre b) (@compactMove F walks) :=
  fun p ↦ ⟨selectedWalk walks p, selectedWalk_path walks p, rfl⟩

example (F : TopologicalCoverFamily D) (walks : HasWalks (compactDeck F)) :
    IsChartWalkMove D (fun b ↦ F.fibre b) (@compactMove F walks) :=
  compactMove_isChartWalkMove F walks

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

/-- **G34 instance: the `compactMove` transport of `fullBasePeriods` is the atlas transport**
of any walk of any chart atlas of the printed common-window family in the same class; for the
Ehresmann atlas of unit 1 this is the Gauss–Manin transport.
Source: `curvePeriodContinuation_transport_eq_atlas`; Voisin, *Hodge Theory I*, §9.2.1.
Paper: weil-qsqrt3 v1.5, §6 (l. 369: H₁ transported over a simply connected D, defining Φ) and
§8.2, paragraph before Lemma 8.3 (l. 494: the lifted period map on the punctured polydisc, via
Schmid (4.12)/CKS (1.15)); general lemma, no paper quantifier; base as in Lemma 8.2 (§8.1,
l. 475). -/
theorem full_base_transport_eq_atlas
    {S : Set (boundary_punctured 17)}
    (A : ChartAtlas (printedCommonWindowFamily hcover hmono).projection S)
    {b c : boundary_punctured 17} (p : Path.Homotopic.Quotient b c)
    (w : AtlasWalk A b c) (hw : pathClass w.toWalk = p)
    (x : b3_periodLattice ℂ (D b).C) :
    (fullBasePeriods hcover hmono walks).transport p x =
      atlasTransport D (fun b ↦ (printedCommonWindowFamily hcover hmono).fibre b)
        (fun b ↦ CommonPrymVariation.periodMark (D b)) w x :=
  curvePeriodContinuation_transport_eq_atlas D
    (fun b ↦ (printedCommonWindowFamily hcover hmono).fibre b)
    (fun b ↦ CommonPrymVariation.periodMark (D b))
    (@compactMove (printedCommonWindowFamily hcover hmono) walks)
    (compactMove_continuation_laws (printedCommonWindowFamily hcover hmono) walks).1
    (fun p q z ↦ (compactMove_continuation_laws (printedCommonWindowFamily hcover hmono) walks).2.1
      p q z)
    (compactMove_isChartWalkMove (printedCommonWindowFamily hcover hmono) walks)
    (cover_products (printedCommonWindowFamily hcover hmono)) A p w hw x

example
    {S : Set (boundary_punctured 17)}
    (A : ChartAtlas (printedCommonWindowFamily hcover hmono).projection S)
    {b c : boundary_punctured 17} (p : Path.Homotopic.Quotient b c)
    (w : AtlasWalk A b c) (hw : pathClass w.toWalk = p)
    (x : b3_periodLattice ℂ (D b).C) :
    (fullBasePeriods hcover hmono walks).transport p x =
      atlasTransport D (fun b ↦ (printedCommonWindowFamily hcover hmono).fibre b)
        (fun b ↦ CommonPrymVariation.periodMark (D b)) w x :=
  full_base_transport_eq_atlas hcover hmono walks A p w hw x

/-- **Application at the consumer.** Inside a simply connected window `U`, for every walk `w` of
the given atlas over `U` whose class is `classIn U hU b c` (the class `flatTransport` uses), the
complexified flat transport of `fullBasePeriods` (the map in `flatSection` and in
`HasLocalPeriodKernelMatrices`) is, on pure tensors, the atlas transport of `w`. Such a walk
exists by `atlasWalk_exists_classIn`.
Source: `full_base_transport_eq_atlas`, `flatTransport_tmul`,
`b2_LatticeLocalSystem.flatTransport`. -/
theorem full_base_flatTransport_eq_atlas
    {U : Set (boundary_punctured 17)} (hU : IsSimplyConnected U)
    (A : ChartAtlas (printedCommonWindowFamily hcover hmono).projection U) (b c : U)
    (w : AtlasWalk A b c)
    (hw : pathClass w.toWalk = b2_LatticeLocalSystem.classIn U hU b c)
    (z : ℂ) (x : (fullBasePeriods hcover hmono walks).fiber b) :
    (fullBasePeriods hcover hmono walks).flatTransport U hU b c (z ⊗ₜ[ℤ] x) =
      z ⊗ₜ[ℤ] (show (fullBasePeriods hcover hmono walks).fiber c from
        atlasTransport D (fun b ↦ (printedCommonWindowFamily hcover hmono).fibre b)
          (fun b ↦ CommonPrymVariation.periodMark (D b)) w x) :=
  (flatTransport_tmul (fullBasePeriods hcover hmono walks) U hU b c z x).trans
    (congrArg (z ⊗ₜ[ℤ] ·) (full_base_transport_eq_atlas hcover hmono walks A _ w hw x))

example
    {U : Set (boundary_punctured 17)} (hU : IsSimplyConnected U)
    (A : ChartAtlas (printedCommonWindowFamily hcover hmono).projection U) (b c : U)
    (w : AtlasWalk A b c)
    (hw : pathClass w.toWalk = b2_LatticeLocalSystem.classIn U hU b c)
    (z : ℂ) (x : (fullBasePeriods hcover hmono walks).fiber b) :
    (fullBasePeriods hcover hmono walks).flatTransport U hU b c (z ⊗ₜ[ℤ] x) =
      z ⊗ₜ[ℤ] (show (fullBasePeriods hcover hmono walks).fiber c from
        atlasTransport D (fun b ↦ (printedCommonWindowFamily hcover hmono).fibre b)
          (fun b ↦ CommonPrymVariation.periodMark (D b)) w x) :=
  full_base_flatTransport_eq_atlas hcover hmono walks hU A b c w hw z x

/-- **The whole flat transport is the base change of the atlas transport.** Under the same walk
`w` in the class `classIn U hU b c`, the `ℂ`-linear equivalence `flatTransport U hU b c` (whose
inverse is applied in `flatSection`, and whose linear map is pushed forward in
`HasLocalPeriodKernelMatrices`) equals `LinearEquiv.baseChange ℤ ℂ` of the atlas transport: the
formula of `flatTransport` with the atlas transport in place of `transport (classIn U hU b c)`.
Source: `full_base_transport_eq_atlas`, `b2_LatticeLocalSystem.flatTransport`. -/
theorem full_base_flatTransport_eq_baseChange
    {U : Set (boundary_punctured 17)} (hU : IsSimplyConnected U)
    (A : ChartAtlas (printedCommonWindowFamily hcover hmono).projection U) (b c : U)
    (w : AtlasWalk A b c)
    (hw : pathClass w.toWalk = b2_LatticeLocalSystem.classIn U hU b c) :
    (fullBasePeriods hcover hmono walks).flatTransport U hU b c =
      LinearEquiv.baseChange ℤ ℂ ((fullBasePeriods hcover hmono walks).fiber b)
        ((fullBasePeriods hcover hmono walks).fiber c)
        (show (fullBasePeriods hcover hmono walks).fiber b ≃+
            (fullBasePeriods hcover hmono walks).fiber c from
          (atlasTransport D (fun b ↦ (printedCommonWindowFamily hcover hmono).fibre b)
            (fun b ↦ CommonPrymVariation.periodMark (D b)) w).toAddEquiv).toIntLinearEquiv := by
  have h : (fullBasePeriods hcover hmono walks).transport (b2_LatticeLocalSystem.classIn U hU b c) =
      (show (fullBasePeriods hcover hmono walks).fiber b ≃+
          (fullBasePeriods hcover hmono walks).fiber c from
        (atlasTransport D (fun b ↦ (printedCommonWindowFamily hcover hmono).fibre b)
          (fun b ↦ CommonPrymVariation.periodMark (D b)) w).toAddEquiv) :=
    AddEquiv.ext fun x ↦ full_base_transport_eq_atlas hcover hmono walks A _ w hw x
  unfold b2_LatticeLocalSystem.flatTransport
  rw [h]

example
    {U : Set (boundary_punctured 17)} (hU : IsSimplyConnected U)
    (A : ChartAtlas (printedCommonWindowFamily hcover hmono).projection U) (b c : U)
    (w : AtlasWalk A b c)
    (hw : pathClass w.toWalk = b2_LatticeLocalSystem.classIn U hU b c) :
    (fullBasePeriods hcover hmono walks).flatTransport U hU b c =
      LinearEquiv.baseChange ℤ ℂ ((fullBasePeriods hcover hmono walks).fiber b)
        ((fullBasePeriods hcover hmono walks).fiber c)
        (show (fullBasePeriods hcover hmono walks).fiber b ≃+
            (fullBasePeriods hcover hmono walks).fiber c from
          (atlasTransport D (fun b ↦ (printedCommonWindowFamily hcover hmono).fibre b)
            (fun b ↦ CommonPrymVariation.periodMark (D b)) w).toAddEquiv).toIntLinearEquiv :=
  full_base_flatTransport_eq_baseChange hcover hmono walks hU A b c w hw

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGaussManinTransport
