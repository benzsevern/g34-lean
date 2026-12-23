module

public import HodgeLean.Foundations.Program.G34Native.Assembly.TopOfOpenUnread
public import HodgeLean.Papers.G34.Assembly.ActualPhiBlockAt

/-! # The sibling final at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, G5i′ at `Φ`)

Unit G5i′ (`TopOfOpenLeray.lean`) restated for a variable flat isomorphism `Φ` into the local system
of F′2's datum. `G34TopOfOpenAt.g34_actual_theoremA_of_open''_at` takes `Φ`, then the binders of the
final `G34TopOfOpenUnread.g34_actual_theoremA_of_open''`
(`Foundations/Program/G34Native/Assembly/TopOfOpenUnread.lean:125–159`) byte for byte, and has its
conclusion `G34TheoremAStatement X`. The proof follows the final theorem's with the substitutions at
`PinAt Φ := pinTransfer prymSlitPin Φ`:

- the slit pin `G34ActualPins.slitComparison` becomes `PinAt Φ` (so the unpacked `hdual` is the
  conjunct filled by unit W1's `G34PhiWire.g34_phi1_of_chainC Φ`);
- `curvePeriodMarks`, `jointAppendixCells` become `curvePeriodMarksAt Φ`, `jointAppendixCellsAt Φ`,
  and the joint mark and joint period are `jointRetainedMarkScaledAt Φ`, `jointPeriodScaledAt Φ`;
- the uniform block is `G34ActualS2At.g34_actual_amended_of_Cor47_uniform_at Φ`.

No `…Leray` declaration at the Leray pin is read; at `Φ := prymFlatIsoLeray` this is the Leray
sibling final (checks module `TopOfOpenAtChecks.lean`), and at chain C's `gmFlatIso` it is unit W3.
The final and its module are not changed (Route A). Assembly instrument: assumes the listed
premises; it is not evidence that they hold.
-/
@[expose] public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits MvPolynomial Set
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Algebraic HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters HodgeLean.Foundations.Analytic HodgeLean.Foundations.Singular
open scoped CategoryTheory.MonObj TensorProduct ContDiff Manifold BigOperators UpperHalfPlane
open Filter Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "E" => (Fin (4 ^ 2) → ℂ)

local notation "Base" => (Fin 17 → ℂ)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "SlitPatch" => (marked_smoothing_domain retainedSmoothingW : Set Base)

namespace G34TopOfOpenAt

set_option maxHeartbeats 400000 in
/-- Implication from nonnegative coefficients on a variable scheme (verbatim copy of the
private theorem of `Assembly/Top.lean:196–220` and `Assembly/TopOfOpenUnread.lean:64–88`, which
another module cannot use).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
private theorem effective_cycle_class_of_nonnegative (X : Scheme.{0}) [CompactSpace X]
    (d : ℕ) {V : Type} [AddCommGroup V] (component : ∀ x : X, Order.coheight x = d → V)
    (cycle : codimensionCycleSubgroup X d) (heffective : ∀ x, 0 ≤ cycle x) :
    cycleClassOnCyclesOfComponents component cycle ∈ AddSubmonoid.closure
      {c | ∃ (x : X) (hx : Order.coheight x = d), c = component x hx} := by
  classical
  let coefficients := compactCycleToFinsupp cycle.val
  let generators : Set V := {c | ∃ (x : X) (hx : Order.coheight x = d), c = component x hx}
  change Finsupp.linearCombination ℤ
    (fun x ↦ if hx : Order.coheight x = d then component x hx else 0) coefficients ∈
      AddSubmonoid.closure generators
  rw [Finsupp.linearCombination_apply]
  refine sum_mem fun x hx ↦ ?_
  have hcodim : Order.coheight x = d := cycle.property x (Finsupp.mem_support_iff.mp hx)
  have hgenerator : component x hcodim ∈ AddSubmonoid.closure generators :=
    AddSubmonoid.subset_closure ⟨x, hcodim, rfl⟩
  have hnonneg : 0 ≤ coefficients x := heffective x
  change coefficients x • (if hx : Order.coheight x = d then component x hx else 0) ∈
    AddSubmonoid.closure generators
  rw [dif_pos hcodim]
  have hsmul : coefficients x • component x hcodim = (coefficients x).toNat • component x hcodim :=
    (congrArg (fun n : ℤ ↦ n • component x hcodim)
      (Int.toNat_of_nonneg hnonneg)).symm.trans (natCast_zsmul _ _)
  rw [hsmul]
  exact nsmul_mem hgenerator _

set_option maxHeartbeats 400000 in
/-- Implication from the nonnegative local lengths of a restricted Hilbert fibre (verbatim copy
of the private theorem of `Assembly/Top.lean:226–232` and `Assembly/TopOfOpenUnread.lean:95–101`).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
private theorem restricted_cycle_class_effective (A : g32t_Sixfold) [IsNoetherian A.X.left]
    (J : A.X.left.IdealSheafData) :
    Top.restrictedHilbertClass A.X (f1_weilDegree A) J ∈ f1_effectiveClasses A (f1_weilDegree A) :=
  effective_cycle_class_of_nonnegative A.X.left (f1_weilDegree A)
    (fun x hx ↦ cycleComponentSheafClass A.X x hx)
    (codimensionFundamentalCycle J (f1_weilDegree A))
    (codimensionFundamentalCycle_coefficients J (f1_weilDegree A)).1


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Theorem A from the read rows at `PinAt Φ`**. For any flat isomorphism `Φ` into the local
system of F′2's datum, the statement of `G34TopOfOpenUnread.g34_actual_theoremA_of_open''` byte for
byte (the 18 hypotheses and Top's parameters `X` and its instances; conclusion the constant
`G34TheoremAStatement X`). The body is the final's with the suppliers at `Φ`: the uniform block is
`G34ActualS2At.g34_actual_amended_of_Cor47_uniform_at Φ` at `retainedPrincipalPaths (PinAt Φ)`, so
the unpacked `hdual` is the conjunct filled by unit W1's `G34PhiWire.g34_phi1_of_chainC Φ`,
`hperiod` the one filled by `G34ActualReferenceAt.g34_actual_hperiod_at Φ`, and the period map on
the germ is `g34_retained_periodMap_on_germ` at `PinAt Φ`, `curvePeriodMarksAt Φ`,
`jointAppendixCellsAt Φ` with the joint mark and period at `Φ`. Source: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), Theorem A (TeX l.77–79), argued in §9 "The group G34 and the proof of
Theorem A" (`sec:g34`, TeX l.527–556), through §8.2 Proposition 8.5 (`prop:boundary`, TeX l.512–521)
and §8.1 Lemma 8.1 first clause (`lem:gm`, TeX l.467–469; checked against source);
`G34TopOfOpenUnread.g34_actual_theoremA_of_open''` (statement and body),
`G34TopOfOpenLeray.g34_actual_theoremA_of_open''_leray` (body),
`G34ActualS2At.g34_actual_amended_of_Cor47_uniform_at`, `g34_top_betti_named`. Assembly instrument:
assumes the listed premises; it is not evidence that they hold. -/
theorem g34_actual_theoremA_of_open''_at {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)
    (cycleIndex : Type) [cycleCountable : Countable cycleIndex]
    (cycleDim : cycleIndex → ℕ) (cycleSpace : cycleIndex → Type)
    [cycleTopology : ∀ i, TopologicalSpace (cycleSpace i)]
    [cycleT2 : ∀ i, T2Space (cycleSpace i)]
    [cycleCharts : ∀ i, ChartedSpace (Fin (cycleDim i) → ℂ) (cycleSpace i)]
    [cycleManifold : ∀ i, IsManifold 𝓘(ℂ, Fin (cycleDim i) → ℂ) ω (cycleSpace i)]
    (cycleProjection : ∀ i, cycleSpace i → B)
    (cycleClass : ∀ i, cycleSpace i → topBettiL.fiber origin)
    (wordLength : cycleIndex → ℕ)
    (cycleIdeal : ∀ i (p : cycleSpace i), Fin (wordLength i) →
      ((F).univ (cycleProjection i p)).X.left.IdealSheafData)
    (hCycleProper : ∀ i, IsProperMap (cycleProjection i))
    (hCycleHolomorphic : ∀ i,
      ContMDiff 𝓘(ℂ, Fin (cycleDim i) → ℂ) 𝓘(ℂ, E) ω (cycleProjection i))
    (hCycleLocallyConstant : ∀ i, IsLocallyConstant (cycleClass i))
    (hCycleClass : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        topBettiL.fiber origin),
      (∀ m (path : Path.Homotopic.Quotient m origin),
        frame m = (topBettiMark m).trans (topBettiL.transport path)) →
      ∀ i p, cycleClass i p = frame (cycleProjection i p)
        (∑ j : Fin (wordLength i),
          let A := (F).univ (cycleProjection i p)
          Top.restrictedHilbertClass A.X (f1_weilDegree A) (cycleIdeal i p j)))
    (hRelative : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        topBettiL.fiber origin),
      (∀ m (path : Path.Homotopic.Quotient m origin),
        frame m = (topBettiMark m).trans (topBettiL.transport path)) →
      ∀ m v, v ∈ f1_fibreClasses (F).univ frame m →
        ∃ i, ∃ p : cycleSpace i, cycleProjection i p = m ∧ cycleClass i p = v)
    (hCor47 : ∀ u (hu : u ∈ SlitPatch ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((Prym).fiber (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (X : Over (Spec ↧ℂ))
    [xGroup : GrpObj X] [xComm : IsCommMonObj X]
    [xIntegral : IsIntegral X.left] [xSmooth : Smooth X.hom]
    [xProjective : IsProjective X.hom] :
    G34TheoremAStatement X := by
  -- The final's unpacking (`TopOfOpenUnread.lean:161–171`) at `PinAt Φ`: Top's proof binders
  -- unpacked under Top's names from the uniform block at `Φ`, in the conjunct order of
  -- `G34TopAmendedBinders.g34_actual_theoremA_of_amendedBinders`.
  obtain ⟨s, hs, hcells, limitPeriod, chart, ψ, columns, e, hblock⟩ :=
    G34ActualS2At.g34_actual_amended_of_Cor47_uniform_at Φ
  obtain ⟨-, -, -, hflat, -⟩ := g34_top_betti_named
  obtain ⟨hWinding, hdual, hperiod, hframe_compat_scalarExtension, hJ, hpol, mapsTo,
      filtration_eq, hgerm, -, han, hψ, hscale, hperiod_compat_marking, hperiod_compat_vhs,
      hψ_compat_graph, hψ_compat_origin, hcolumns, hcolumns_zero, hcolumns_compat_motion,
      he_compat_chart, hderivative⟩ :=
    hblock (G34ActualPins.retainedPrincipalPaths (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ)) hCor47
  -- `Assembly/Top.lean:437–464` (l.428–436, the `restrictedIdeal` let, and l.462–463, its use
  -- through `hHilbertIdeal`, are removed with their binders).
  have hSpread : ∃ C : Set (Set B), C.Countable ∧
      (∀ Z ∈ C, IsClosedAnalytic E Z) ∧ {m | wtr_WeilAlg ((F).univ m)} = ⋃₀ C := by
    letI := wtr_domain_simplyConnectedSpace 4
    let S : ∀ m, Submodule ℚ (HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m))) :=
      fun m ↦ weilClassOf (finiteBetti_abelian ((F).univ m).X)
        (spec_bettiDeRhamIso_abelian ((F).univ m).X)
        (hodgeDecomposition_of_abelian ((F).univ m).X)
        (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
        (((F).member m).polarized.isWeilType)
    obtain ⟨frame, W, hPath, hImage⟩ :=
      exists_transportFrame origin _ topBettiL.fiber topBettiMark (fun path ↦ topBettiL.transport path) S hflat
    exact weilAlgLocusSpreading (F).univ frame W (fun m _ ↦ hImage m)
      (fun m ↦ ((F).member m).polarized.isWeilType)
      { «ι» := cycleIndex
        dim := cycleDim
        P := cycleSpace
        π := cycleProjection
        proper := hCycleProper
        holomorphic := hCycleHolomorphic
        cls := cycleClass
        cls_locallyConstant := hCycleLocallyConstant
        incidence := fun m v ↦ ⟨hRelative frame hPath m v, by
          rintro ⟨i, p, rfl, rfl⟩
          rw [hCycleClass frame hPath i p]
          refine ⟨_, AddSubmonoid.sum_mem _ (fun j _ ↦ ?_), rfl⟩
          exact restricted_cycle_class_effective _ (cycleIdeal i p j)⟩ }
  -- `Assembly/Top.lean:465–475`.
  let S := {u : Base // u ∈ SlitPatch ∩ (g34UnitGerm : Set Base)}
  let select (u : S) := retainedSmoothingSelector ⟨u.val, u.property.1⟩
  let fibre (u : S) := (Prym).fiber (select u)
  let Ψ := g34_retained_periodMap_on_germ
      (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ) (G34PinCellsAt.curvePeriodMarksAt Φ)
      (G34PinCellsAt.jointAppendixCellsAt Φ) G34ActualWinding.g34Winding hWinding hdual hperiod
      hframe_compat_scalarExtension G34ActualPins.retainedSeed
      (G34JointPeriodAt.jointRetainedMarkScaledAt Φ hs) hJ hpol
      (G34JointPeriodAt.jointPeriodScaledAt Φ hs hcells) mapsTo limitPeriod filtration_eq
      (G34FlatPositiveMark.flatPositiveMark
        (G34ActualPins.retainedPrincipalPaths (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ))
        (G34PinCellsAt.jointAppendixCellsAt Φ))
      (G34ActualPins.retainedPrincipalPaths (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ))
      g34UnitGerm hgerm han chart ψ hψ hscale
      hperiod_compat_marking hperiod_compat_vhs hψ_compat_graph hψ_compat_origin columns hcolumns hcolumns_zero e
      hcolumns_compat_motion he_compat_chart hderivative
  exact g34b_theoremA_of_boundary_using_isog_transport F fibre
    (fun u ↦ g34h_fiber_polarized Prym (select u))
    (fun u ↦ marked_geometric_parabolic_polarization (select u))
    Ψ (fun u ↦ hCor47 u u.property) hSpread X

end G34TopOfOpenAt

end HodgeLean.Papers.G34

#print axioms HodgeLean.Papers.G34.G34TopOfOpenAt.g34_actual_theoremA_of_open''_at
