module

public import HodgeLean.Foundations.Program.G34Native.Assembly.TopAmendedBinders
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualS2
public import HodgeLean.Foundations.Program.G34Native.Assembly.TopBetti
/-! # Theorem A at the actual pins without the unread binders (W1 + W2)

`G34TopOfOpenUnread.g34_actual_theoremA_of_open''`: the conclusion of
`G34TopOfOpen.g34_actual_theoremA_of_open'` (the same constant, `G34TheoremAStatement X`) from that
theorem's hypotheses minus the binders that Top's body (`Assembly/Top.lean:427–475`) never reads:
the 20 tier-A rows, the five Hilbert binders `hilbertSpace`, `universalIdeal`, `hilbertPoint`,
`hHilbertBase`, `hHilbertIdeal`, and the seven further unread binders `minimumDegree`, `hGrowth`,
`M`, `relativeA`, `q`, `fibreIso`, `hilbertPoly`.

The proof is Top's body, `Assembly/Top.lean:428–475`, verbatim up to (i) the removal of the
`restrictedIdeal` let (l.428–436) and of its use through `hHilbertIdeal` (l.462–463), which the
binder removals force, the effectivity step then applying to `cycleIdeal` directly; (ii) the
common choice of `g34_actual_theoremA_of_open'` written in place of Top's data binders
(`L := topBettiL`, `mark := topBettiMark`, the actual pins, `principalPath :=
G34ActualPins.retainedPrincipalPaths G34ActualPins.slitComparison`, `germ := g34UnitGerm`), whose
proof binders are unpacked under Top's names from `g34_top_betti_named` and
`G34ActualS2.g34_actual_amended_of_Cor47_uniform` exactly as
`G34TopAmendedBinders.g34_actual_theoremA_of_amendedBinders` feeds them to Top.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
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

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "E" => (Fin (4 ^ 2) → ℂ)

local notation "Base" => (Fin 17 → ℂ)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "SlitPatch" => (marked_smoothing_domain retainedSmoothingW : Set Base)

namespace G34TopOfOpenUnread

set_option maxHeartbeats 400000 in
/-- Implication from nonnegative coefficients on a variable scheme (verbatim copy of the
private theorem of `Assembly/Top.lean:196–220`, which another module cannot use).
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
of the private theorem of `Assembly/Top.lean:226–232`).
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
/-- **Theorem A from the read rows** (W1 + W2). The conclusion of
`G34TopOfOpen.g34_actual_theoremA_of_open'`, the same constant `G34TheoremAStatement X`, from its
hypotheses minus the 32 binders Top's body does not read: the 20 tier-A rows (`moduliFiniteType`,
`moduliQuasiCompact`, `moduliSeparated`, `hqOrbit`, `resolvedSource` … `hResolvedSlotPoint`,
`goodIndex` … `hGoodWordComparison`), the five Hilbert binders `hilbertSpace`,
`universalIdeal`, `hilbertPoint`, `hHilbertBase`, `hHilbertIdeal`, and the seven binders
`minimumDegree`, `hGrowth`, `M`, `relativeA`, `q`, `fibreIso`, `hilbertPoly`. No remaining binder
is strengthened. 18 hypotheses (table in `Assembly/TopOfOpenUnreadChecks.lean`); `X` and its
instances are Top's parameters.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), Theorem A (TeX l.77–79),
argued in §9 "The group G34 and the proof of Theorem A" (`sec:g34`, TeX l.527–556), through §6
Lemma 6.1 (`lem:locus`, TeX l.352–362);
`g34_actual_theoremA_of_premises` (body `Assembly/Top.lean:428–475`),
`G34TopOfOpen.g34_actual_theoremA_of_open'`, `G34ActualS2.g34_actual_amended_of_Cor47_uniform`,
`g34_top_betti_named`.
PHI-1 is consumed by this body via `G34ActualS2.g34_actual_amended_of_Cor47_uniform`
(`actual_hdual`, definitional `D`).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_actual_theoremA_of_open''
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
  -- The common choice of `g34_actual_theoremA_of_open'` (`Assembly/TopOfOpen.lean:217–220`):
  -- Top's proof binders unpacked under Top's names, in the conjunct order of
  -- `G34TopAmendedBinders.g34_actual_theoremA_of_amendedBinders`.
  obtain ⟨s, hs, hcells, limitPeriod, chart, ψ, columns, e, hblock⟩ :=
    G34ActualS2.g34_actual_amended_of_Cor47_uniform
  obtain ⟨-, -, -, hflat, -⟩ := g34_top_betti_named
  obtain ⟨hWinding, hdual, hperiod, hframe_compat_scalarExtension, hJ, hpol, mapsTo,
      filtration_eq, hgerm, -, han, hψ, hscale, hperiod_compat_marking, hperiod_compat_vhs,
      hψ_compat_graph, hψ_compat_origin, hcolumns, hcolumns_zero, hcolumns_compat_motion,
      he_compat_chart, hderivative⟩ :=
    hblock (G34ActualPins.retainedPrincipalPaths G34ActualPins.slitComparison) hCor47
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
  let Ψ := g34_retained_periodMap_on_germ G34ActualPins.slitComparison G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells G34ActualWinding.g34Winding hWinding hdual hperiod hframe_compat_scalarExtension G34ActualPins.retainedSeed (G34RetainedMarkNonchoice.jointRetainedMarkScaled hs) hJ hpol (G34JointPeriodScaled.jointPeriodScaled hs hcells) mapsTo limitPeriod filtration_eq (G34FlatPositiveMark.flatPositiveMark (G34ActualPins.retainedPrincipalPaths G34ActualPins.slitComparison) G34ActualJointMark.jointAppendixCells) (G34ActualPins.retainedPrincipalPaths G34ActualPins.slitComparison)
      g34UnitGerm hgerm han chart ψ hψ hscale
      hperiod_compat_marking hperiod_compat_vhs hψ_compat_graph hψ_compat_origin columns hcolumns hcolumns_zero e
      hcolumns_compat_motion he_compat_chart hderivative
  exact g34b_theoremA_of_boundary_using_isog_transport F fibre
    (fun u ↦ g34h_fiber_polarized Prym (select u))
    (fun u ↦ marked_geometric_parabolic_polarization (select u))
    Ψ (fun u ↦ hCor47 u u.property) hSpread X

#print axioms g34_actual_theoremA_of_open''

end G34TopOfOpenUnread

end HodgeLean.Foundations.Program.G34Native
