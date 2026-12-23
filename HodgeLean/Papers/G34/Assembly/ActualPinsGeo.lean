module

public import HodgeLean.Papers.G34.Assembly.ActualPinsGeoProofs

@[expose] public section

/-!
# The geometric slit datum and slit pin (Leray chain S, unit G3)

`slitComparisonGeo` is the slit datum `SD'`: the chosen datum
`SD = rootData G34ActualPins.slitComparison.data` carried along the flat isomorphism
`Ψ' = slitPrymFlatIso : L_geo^Prym ≅ SD.variation.L`. Its variation is
`SD.variation.transfer Ψ'` (unit L4), so its local system is `L_geo^Prym = prymCohomology` itself
(`slitComparisonGeo_L`, by `transfer_L`); its lattice is `Ψ'⁻¹` of `SD.lattice`, its comparison is
`SD.compare ∘ Ψ'`, and every other field is copied. `slitComparisonPinGeo` is the matching
`G34SlitComparisonPin`: the unit-slit datum carried along `Ψ'`, with `radius_eq` and `anchor_eq`
unchanged and the flat quadratic action conjugated by `Ψ'`.

Both are instances of two general constructions, `dataTransfer` (any `MarkedDiagonalIntegralDataOf`
along any flat isomorphism) and `pinTransfer` (any slit pin along any flat isomorphism into its
root local system), whose field laws are the theorems below.

Scope: definitions and their transport laws. The identification `SD.variation.L = H^∨` is read once,
inside `slitPrymFlatIso`, to move `F`, `Q`, the lattice and the comparison; no transport is moved
through it here. Not claimed: Top's `hdual` at the new pin (unit G4), the re-pinning of the other
conjuncts of the final (unit G5), or the meridian value of the transport (unit G2).
`G34ActualPins.slitComparison` and every file that names it are unchanged.

Assembly instrument: assumes the listed premises.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped TensorProduct Manifold ContDiff

namespace HodgeLean.Papers.G34.G34ActualPinsGeo

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBasePrymTransport (periods)
open PrymCohomology (prymCohomology prymCohomologyMap)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "rootSlit" =>
  MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data

/-- The carried lattice is finitely generated: it is the image of `Λ b` under the additive
equivalence `Φ_b⁻¹`.
Source: Mathlib `Submodule.comap_equiv_eq_map_symm`, `Submodule.FG.map`. -/
theorem transferLattice_fg {B : Type*} [TopologicalSpace B] {L' L : d1_LocalSystem B}
    (Φ : L'.FlatIso L) (Λ : ∀ b, Submodule ℤ (L.fiber b)) (b : B) (hfg : (Λ b).FG) :
    (transferLattice Φ Λ b).FG :=
  transferLattice_fg_aux Φ Λ b hfg

example {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B) (b : B) :
    (transferLattice (d1_LocalSystem.FlatIso.refl L) (fun _ ↦ ⊥) b).FG :=
  transferLattice_fg _ _ b Submodule.fg_bot

/-- The carried lattice spans the fibre over `ℚ`: its `ℚ`-span is `Φ_b⁻¹` of the span of `Λ b`.
Source: Mathlib `Submodule.span_image`, `Submodule.map_top`. -/
theorem transferLattice_span {B : Type*} [TopologicalSpace B] {L' L : d1_LocalSystem B}
    (Φ : L'.FlatIso L) (Λ : ∀ b, Submodule ℤ (L.fiber b)) (b : B)
    (hspan : Submodule.span ℚ (Λ b : Set (L.fiber b)) = ⊤) :
    Submodule.span ℚ (transferLattice Φ Λ b : Set (L'.fiber b)) = ⊤ :=
  transferLattice_span_aux Φ Λ b hspan

example {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B) (b : B)
    (hspan : Submodule.span ℚ ((⊤ : Submodule ℤ (L.fiber b)) : Set (L.fiber b)) = ⊤) :
    Submodule.span ℚ (transferLattice (d1_LocalSystem.FlatIso.refl L) (fun _ ↦ ⊤) b :
      Set (L.fiber b)) = ⊤ :=
  transferLattice_span _ _ b hspan

/-- The carried lattice is stable under transport, since `Φ` intertwines the two transports. Source:
`d1_LocalSystem.FlatIso.flat` (Deligne, LNM 163 (1970), ch. I, §1, citation not checked against the
text). -/
theorem transferLattice_flat {B : Type*} [TopologicalSpace B] {L' L : d1_LocalSystem B}
    (Φ : L'.FlatIso L) (Λ : ∀ b, Submodule ℤ (L.fiber b))
    (hflat : ∀ b b' (γ : Path.Homotopic.Quotient b b') x, x ∈ Λ b → L.transport γ x ∈ Λ b') :
    ∀ b b' (γ : Path.Homotopic.Quotient b b') x, x ∈ transferLattice Φ Λ b →
      L'.transport γ x ∈ transferLattice Φ Λ b' :=
  transferLattice_flat_aux Φ Λ hflat

example {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B) :
    ∀ b b' (γ : Path.Homotopic.Quotient b b') x,
      x ∈ transferLattice (d1_LocalSystem.FlatIso.refl L) (fun _ ↦ ⊤) b →
      L.transport γ x ∈ transferLattice (d1_LocalSystem.FlatIso.refl L) (fun _ ↦ ⊤) b' :=
  transferLattice_flat _ _ (fun _ _ _ _ _ ↦ Submodule.mem_top)

/-- An effective filtration stays effective under transfer: `F' 0 b = (Φ_b ⊗ ℂ)⁻¹ ⊤ = ⊤`.
Source: Mathlib `Submodule.comap_top`; `d1_PolarizedVHS.transfer_mem_F`. -/
theorem transfer_effective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B} (Φ : L'.FlatIso V.L)
    (heff : ∀ b, V.F 0 b = ⊤) :
    ∀ b, (V.transfer Φ).F 0 b = ⊤ :=
  transfer_effective_aux V Φ heff

/-- The carried comparison carries the transferred filtration to the Hodge filtration of the
selected fibre: `(Φ_b⁻¹ ⊗ ℂ)`-preimage followed by `(D.compare ∘ Φ_b) ⊗ ℂ` is `D.compare ⊗ ℂ`.
Source: `MarkedDiagonalIntegralDataOf.compare_filtration`; Mathlib
`LinearMap.baseChange_comp`, `Submodule.map_comap_eq_of_surjective`. -/
theorem transferCompare_filtration {F : g34h_PrymFamily}
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)} {s : marked_smoothing_domain W → F.S}
    (D : MarkedDiagonalIntegralDataOf F W s) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso D.variation.L) (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    ((D.variation.transfer Φ).F 1 b).map ((transferCompare D Φ b hb).toLinearMap.baseChange ℂ) =
      b60c_F (F.fiber (s ⟨_, D.chart_mem b hb⟩)) :=
  transferCompare_filtration_aux D Φ b hb

/-- The carried comparison carries the transferred form to the polarization of the selected
fibre: both sides are `D.Q b (Φ_b x) (Φ_b y)`.
Source: `MarkedDiagonalIntegralDataOf.compare_polarization`;
`d1_PolarizedVHS.transfer_Q_apply`. -/
theorem transferCompare_polarization {F : g34h_PrymFamily}
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)} {s : marked_smoothing_domain W → F.S}
    (D : MarkedDiagonalIntegralDataOf F W s) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso D.variation.L) (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x y : L'.fiber b) :
    let P := F
    let k := s ⟨_, D.chart_mem b hb⟩
    (D.variation.transfer Φ).Q b x y =
      polarizationForm (torusCohomology_cupProductOf (P.fiber k).X) (P.nondegenerate k)
        (transferCompare D Φ b hb x) (transferCompare D Φ b hb y) :=
  transferCompare_polarization_aux D Φ b hb x y

/-- The carried lattice is the integral locus of the carried comparison: `x` lies in it iff
`Φ_b x` lies in `D.lattice b`.
Source: `MarkedDiagonalIntegralDataOf.compare_integral`; Mathlib `Submodule.mem_comap`. -/
theorem transferCompare_integral {F : g34h_PrymFamily}
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)} {s : marked_smoothing_domain W → F.S}
    (D : MarkedDiagonalIntegralDataOf F W s) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso D.variation.L) (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : L'.fiber b) :
    x ∈ transferLattice Φ D.lattice b ↔
      ∀ l, ∃ m : ℤ, b63g4_periodEval (F.fiber (s ⟨_, D.chart_mem b hb⟩)).X l
        (transferCompare D Φ b hb x) = (m : ℚ) :=
  transferCompare_integral_aux D Φ b hb x

/-- **A slit datum carried along a flat isomorphism.** For `D` and `Φ : L' ≅ D.variation.L`:
variation `D.variation.transfer Φ` (local system `L'`), lattice `Φ⁻¹ (D.lattice)`, comparison
`D.compare ∘ Φ`; radius, chart, reference copied.
Source: `MarkedDiagonalIntegralDataOf` (G34 v1.5, Proposition 3.1 and Lemma 8.2, checked against
source); `d1_PolarizedVHS.transfer` (unit L4). -/
def dataTransfer {F : g34h_PrymFamily} {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → F.S} (D : MarkedDiagonalIntegralDataOf F W s)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L) :
    MarkedDiagonalIntegralDataOf F W s where
  radius := D.radius
  radius_pos := D.radius_pos
  chart_mem := D.chart_mem
  variation := D.variation.transfer Φ
  weight_one := D.weight_one
  effective := transfer_effective D.variation Φ D.effective
  lattice := transferLattice Φ D.lattice
  lattice_fg b := transferLattice_fg Φ D.lattice b (D.lattice_fg b)
  lattice_span b := transferLattice_span Φ D.lattice b (D.lattice_span b)
  lattice_flat := transferLattice_flat Φ D.lattice D.lattice_flat
  compare := transferCompare D Φ
  compare_filtration := transferCompare_filtration D Φ
  compare_polarization := transferCompare_polarization D Φ
  compare_integral := transferCompare_integral D Φ
  reference := D.reference
  reference_pos := D.reference_pos

example {F : g34h_PrymFamily} {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → F.S} (D : MarkedDiagonalIntegralDataOf F W s) :
    MarkedDiagonalIntegralDataOf F W s :=
  dataTransfer D (d1_LocalSystem.FlatIso.refl _)

/-- The variation of the carried datum is the transferred variation.
Source: definition of `dataTransfer`. -/
theorem dataTransfer_variation {F : g34h_PrymFamily} {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → F.S} (D : MarkedDiagonalIntegralDataOf F W s)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L) :
    (dataTransfer D Φ).variation = D.variation.transfer Φ :=
  rfl

/-- Reading the carried unit-slit datum on the root plumbing chart is carrying the root datum.
Source: definitions of `MarkedPhiPoweredTransportSplit.rootData` and `dataTransfer`. -/
theorem rootData_dataTransfer
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L) :
    MarkedPhiPoweredTransportSplit.rootData (dataTransfer D Φ) =
      dataTransfer (MarkedPhiPoweredTransportSplit.rootData D) Φ :=
  rfl

set_option maxHeartbeats 400000 in
/-- The flat quadratic action of a slit pin, conjugated by a flat isomorphism `Φ`, is flat on `L'`
and is carried by `D.compare ∘ Φ` to the quadratic action of the selected fibre.
Source: `G34SlitComparisonPin.flat_quadratic_action` (G34 v1.5, §8.2, Lemma 8.3, checked against
source); `d1_LocalSystem.FlatIso.flat`. -/
theorem pinTransfer_flat_quadratic_action (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L) :
    ∃ A : ∀ b, Module.End ℚ (L'.fiber b),
      (∀ {b d} (p : Path.Homotopic.Quotient b d) x,
        L'.transport p (A b x) = A d (L'.transport p x)) ∧
      ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        transferCompare (MarkedPhiPoweredTransportSplit.rootData P.data) Φ b hb (A b x) =
          ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
            (markedRootPlumbingSelector markedRootPlumbingExponent
              ⟨_, (MarkedPhiPoweredTransportSplit.rootData P.data).chart_mem b hb⟩)).W.J
            (transferCompare (MarkedPhiPoweredTransportSplit.rootData P.data) Φ b hb x) :=
  pinTransfer_flat_quadratic_action_aux P Φ

set_option maxHeartbeats 400000 in
/-- **A slit pin carried along a flat isomorphism** `Φ : L' ≅ (rootData P.data).variation.L`:
data `dataTransfer P.data Φ`, the same radius and anchor laws, the flat quadratic action
conjugated by `Φ`.
Source: `G34SlitComparisonPin` (G34 v1.5, §8.2, Lemma 8.3, checked against source);
`dataTransfer`, `pinTransfer_flat_quadratic_action`. -/
def pinTransfer (P : G34SlitComparisonPin) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L) :
    G34SlitComparisonPin where
  data := dataTransfer P.data Φ
  radius_eq := P.radius_eq
  anchor_eq := P.anchor_eq
  flat_quadratic_action := pinTransfer_flat_quadratic_action P Φ

example (P : G34SlitComparisonPin) : G34SlitComparisonPin :=
  pinTransfer P (d1_LocalSystem.FlatIso.refl _)

/-- The root local system of the carried pin is `L'`.
Source: `d1_PolarizedVHS.transfer_L` (unit L4); definition of `pinTransfer`. -/
theorem pinTransfer_L (P : G34SlitComparisonPin) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L) :
    (MarkedPhiPoweredTransportSplit.rootData (pinTransfer P Φ).data).variation.L = L' :=
  rfl

/-- `Φ` intertwines the root transport of the carried pin with that of `P`.
Source: `d1_PolarizedVHS.transfer_transport` (unit L4). -/
theorem pinTransfer_transport (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    {b b' : boundary_punctured 17} (γ : Path.Homotopic.Quotient b b') (x : L'.fiber b) :
    (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L.transport γ (Φ.equiv b x) =
      Φ.equiv b' ((MarkedPhiPoweredTransportSplit.rootData (pinTransfer P Φ).data).variation.L.transport
        γ x) :=
  d1_PolarizedVHS.transfer_transport _ Φ γ x

/-- The root comparison of the carried pin is `compare ∘ Φ`.
Source: definitions of `pinTransfer`, `dataTransfer`, `transferCompare`. -/
theorem pinTransfer_compare (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    (MarkedPhiPoweredTransportSplit.rootData (pinTransfer P Φ).data).compare b hb =
      (Φ.equiv b).trans ((MarkedPhiPoweredTransportSplit.rootData P.data).compare b hb) :=
  rfl

/-- The root reference of the carried pin is that of `P`.
Source: definitions of `pinTransfer`, `dataTransfer`. -/
theorem pinTransfer_reference (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L) :
    (MarkedPhiPoweredTransportSplit.rootData (pinTransfer P Φ).data).reference =
      (MarkedPhiPoweredTransportSplit.rootData P.data).reference :=
  rfl

set_option maxHeartbeats 400000 in
/-- **`SD'`, the geometric slit datum.** The chosen datum `SD = rootData slitComparison.data`
carried along `Ψ' = slitPrymFlatIso : L_geo^Prym ≅ SD.variation.L`. Source: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §8.1, l.465–469 (the local system of the family, checked against source);
`MarkedRelativePrym.marked_relative_prym_integral_data` (for the fields of `SD`); `dataTransfer`,
`slitPrymFlatIso`. -/
def slitComparisonGeo :
    MarkedDiagonalIntegralData (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent) :=
  dataTransfer (rootSlit) slitPrymFlatIso

set_option maxHeartbeats 400000 in
/-- **The geometric slit pin**: `G34ActualPins.slitComparison` carried along `Ψ'`.
Source: `pinTransfer`, `slitPrymFlatIso`. -/
def slitComparisonPinGeo : G34SlitComparisonPin :=
  pinTransfer G34ActualPins.slitComparison slitPrymFlatIso

set_option maxHeartbeats 400000 in
/-- The root datum of the geometric pin is `slitComparisonGeo`.
Source: `rootData_dataTransfer`. -/
theorem slitComparisonPinGeo_rootData :
    MarkedPhiPoweredTransportSplit.rootData slitComparisonPinGeo.data = slitComparisonGeo :=
  rootData_dataTransfer _ _

set_option maxHeartbeats 400000 in
/-- The variation of `SD'` is `SD.variation.transfer Ψ'`.
Source: `dataTransfer_variation`. -/
theorem slitComparisonGeo_variation :
    slitComparisonGeo.variation = (rootSlit).variation.transfer slitPrymFlatIso :=
  dataTransfer_variation _ _

set_option maxHeartbeats 400000 in
/-- **The local system of `SD'` is `L_geo^Prym` itself.**
Source: `d1_PolarizedVHS.transfer_L` (unit L4). -/
theorem slitComparisonGeo_L :
    slitComparisonGeo.variation.L = prymCohomology hcoverActual hmonoActual walksActual :=
  d1_PolarizedVHS.transfer_L _ _

set_option maxHeartbeats 400000 in
/-- The comparison of `SD'` is `SD.compare ∘ Ψ'`.
Source: definition of `dataTransfer`. -/
theorem slitComparisonGeo_compare (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    slitComparisonGeo.compare b hb = (slitPrymFlatIso.equiv b).trans ((rootSlit).compare b hb) :=
  rfl

set_option maxHeartbeats 400000 in
/-- `Ψ'` intertwines the transport of `SD'` with the transport of `SD`.
Source: `d1_PolarizedVHS.transfer_transport` (unit L4). -/
theorem slitComparisonGeo_transport {b b' : boundary_punctured 17}
    (γ : Path.Homotopic.Quotient b b') (x : slitComparisonGeo.variation.L.fiber b) :
    (rootSlit).variation.L.transport γ (slitPrymFlatIso.equiv b x) =
      slitPrymFlatIso.equiv b' (slitComparisonGeo.variation.L.transport γ x) :=
  d1_PolarizedVHS.transfer_transport _ _ γ x

set_option maxHeartbeats 400000 in
/-- `Ψ'` is unit G1's map `prymCohomologyMap` on every vector, up to the identification of fibres
`SD.variation.L = b2b_dualLocalSystem H`.
Source: `d1_LocalSystem.FlatIso.ofEq_apply_heq`; definitions of `slitPrymFlatIso`, `prymFlatIso`. -/
theorem slitPrymFlatIso_heq (b : boundary_punctured 17)
    (y : (prymCohomology hcoverActual hmonoActual walksActual).fiber b) :
    HEq (slitPrymFlatIso.equiv b y) (prymCohomologyMap hcoverActual hmonoActual walksActual b y) :=
  d1_LocalSystem.FlatIso.ofEq_apply_heq G34ActualHdual.actual_L_eq_dual.symm b
    ((prymFlatIso hcoverActual hmonoActual walksActual).equiv b y)

end HodgeLean.Papers.G34.G34ActualPinsGeo

#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.transferLattice_fg
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.transferLattice_span
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.transferLattice_flat
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.transfer_effective
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.transferCompare_filtration
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.transferCompare_polarization
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.transferCompare_integral
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.pinTransfer_flat_quadratic_action
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.slitComparisonGeo
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.slitComparisonPinGeo
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.slitComparisonGeo_L
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.slitComparisonGeo_transport
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeo.slitPrymFlatIso_heq
