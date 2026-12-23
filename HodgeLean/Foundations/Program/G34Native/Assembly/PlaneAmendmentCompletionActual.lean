module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentWitnessActual
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentChartLemmas
public import HodgeLean.Foundations.Program.G34Native.MarkedRootLimitProjectors
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriods
import HodgeLean.Foundations.Program.G34Native.BoundaryMonodromyInverse
import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySelectedLimit
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDiagonalMonodromy
import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliers
import HodgeLean.Foundations.Program.LimitMixedHodge

/-! # The amended conjuncts §2.3–2.7 at Top's constants, reduced to named suppliers (exploratory)

Base: `AmendedTopBinders` (`PlaneAmendmentWitnessActual`) and `amended_vhs_conjunct`
(`PlaneAmendmentTransversalActual`).

* `limitPeriod_unique`: the §2.2 plane equation pins `limitPeriod u` (the untwist, the left
  embedding and the paper graph are injective). So every function meeting §2.2 on `V ∩ germ`
  agrees there with the pointwise one of `amended_vhs_conjunct` (`limitPeriod_eqOn`), and, `V ∩
  germ` being open, has the same derivative (`limitPeriod_fderiv_eq`).
* `amended_completion_of_suppliers`: from Top's model-side binders (as written, at Top's
  constants) and `LimitPeriodSuppliers` for every function meeting §2.2, there exist
  `limitPeriod`, `chart`, `ψ`, `columns`, `e` with `AmendedTopBinders` (every conjunct, §2.2–2.7).
  `LimitPeriodSuppliers` is three named analytic inputs, none of them an amended conjunct:
  (S1) `limitPeriod` is differentiable on `V ∩ germ`; (S2) `limitPeriod − K_u` (with
  `K_u = Σ ℓ_j(u) Q_j`) extends analytically across `0` with value at `0` a paper plane whose
  image is `limitPullback`; (S3) `d period` and `d limitPeriod` have the same kernel on `V ∩
  germ`. Main has no supplier of S1–S3 at Top's binders.
* `selected_limit_rank_copy`: a public copy of the private `selected_limit_rank` of
  `PeriodMap.lean` (statement quoted in its docstring), and `limitPullback_finrank` from Top's frame
  binders.

Nothing imports this file; `Top`, `TopSplit`, `PeriodMap` and every statement are unchanged.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34PlaneCompletionActual

open MarkedReferencePrymEndpoint (boundaryAnchor index)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open G34PlaneAmendmentJointWitness (paperGraph mem_paperGraph nilMap)

local notation "Base" => (Fin 17 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ
local notation "W" => retainedSmoothingW
local notation "V" => (marked_smoothing_domain W : Set Base)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
local notation "H" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
set_option hygiene false in
local notation "hr" => slitPin.radius_eq
set_option hygiene false in
local notation "href" => slitPin.anchor_eq
set_option quotPrecheck false in
local notation "loop(" j ")" => Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (D).reference) j)
set_option quotPrecheck false in
local notation "T(" j ")" => (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap
local notation "root" => hp_embed QuadraticAlgebra.omega
set_option quotPrecheck false in
local notation "E" => (marked_diagonal_operator D).eigenspace root
local notation "c" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "M(" j ")" => g34b_Mlog hp_embed 1 c j
local notation "Braid" =>
  FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint)
set_option hygiene false in
local notation "limitPlane" => e1_limitHodge (marked_diagonal_variation D)
  (MarkedDiagonalIntegralDataOf.reference D) 1
local macro "flattenGraph" f:term:arg : term =>
  `(fun i : Fin (4 ^ 2) ↦
    let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
    (LinearMap.toMatrix' ($f : Block →L[ℂ] Block).toLinearMap) ij.1 ij.2)
local macro "Mblock(" j:term ")" : term =>
  `(LinearMap.toContinuousLinearMap ((LinearMap.fst ℂ Block Block) ∘ₗ
    (marked_root_limit_chart true).toLinearMap ∘ₗ
      Matrix.toLin' (g34b_Mlog hp_embed 1 (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) $j) ∘ₗ
    (marked_root_limit_chart true).symm.toLinearMap ∘ₗ LinearMap.inr ℂ Block Block))

/-! ### The printed logarithms in block form -/

/-- The upper-right block of the printed logarithm `M_j`: `6 · X_j` over `ℂ`. -/
def printedQ (j : Fin 17) : Mat :=
  ((markedRootPlumbingCenterOrder : ℕ) : ℂ) • (g34b_X j).map hp_embed

set_option maxHeartbeats 400000 in
/-- The printed logarithms are block logarithms `[[0, Q_j], [0, 0]]`.
Source: `g34b_Mlog`, `g34b_N` (compare `G34PlaneTransversalActual.mlog_zero_blocks` at `j = 0`). -/
theorem mlog_eq_blockLog :
    g34b_Mlog hp_embed 1 c = G34PlaneWitnessTop.blockLog printedQ := by
  funext j
  ext i k
  cases i <;> cases k <;>
    simp [g34b_Mlog, g34b_N, G34PlaneWitnessTop.blockLog, printedQ, Matrix.fromBlocks]

/-- The note's `K_u = Σ ℓ_j(u) Q_j` as a matrix (`limitMat` at `Y₀ = 0`). -/
def shearMat (u : Base) : Mat := G34PlaneWitnessTop.limitMat 0 printedQ u

/-- The `Mblock j`, flattened, is `Q_j`. -/
theorem flattenGraph_Mblock (j : Fin 17) :
    flattenGraph (Mblock(j)) = G34PlaneWitnessTop.ofMatL (printedQ j) := by
  have h := G34PlaneWitnessTop.flattenGraph_mblock_blockLog printedQ j
  rw [← mlog_eq_blockLog] at h
  exact h

theorem wtr_toMat_eq_symm (z : Period) : wtr_toMat 4 z = G34PlaneWitnessTop.ofMatL.symm z := rfl

set_option maxHeartbeats 400000 in
/-- Top's printed untwist acts on paper graphs as the translation by `K_u`.
Source: `G34PlaneWitnessTop.untwistOf_blockLog`, `paperGraph_map_one_sub_nilMap`. -/
theorem printedUntwist_range (u : Base) (A : Mat) :
    (LinearMap.range ((Matrix.toLin' A).prod LinearMap.id)).map
        (MarkedFullSlitMarking.printedUntwist 1 c u) =
      LinearMap.range ((Matrix.toLin' (A - shearMat u)).prod LinearMap.id) := by
  rw [G34PlaneWitnessTop.printedUntwist_eq_untwistOf, mlog_eq_blockLog,
    G34PlaneWitnessTop.untwistOf_blockLog]
  change (paperGraph _).map _ = paperGraph _
  rw [G34PlaneWitnessTop.paperGraph_map_one_sub_nilMap, ← map_sub]
  congr 2
  simp [shearMat, G34PlaneWitnessTop.limitMat]

/-- The paper graph determines its matrix. -/
theorem range_prod_injective {A B : Mat}
    (h : LinearMap.range ((Matrix.toLin' A).prod LinearMap.id) =
      LinearMap.range ((Matrix.toLin' B).prod LinearMap.id)) : A = B := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro y
  have hy : ((Matrix.toLin' A y, y) : Block × Block) ∈ paperGraph (Matrix.toLin' B) := by
    change _ ∈ LinearMap.range ((Matrix.toLin' B).prod LinearMap.id)
    rw [← h]
    exact ⟨y, rfl⟩
  exact (mem_paperGraph _ _).1 hy

section Pins

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

/-! ### Uniqueness of the §2.2 `limitPeriod` -/

set_option maxHeartbeats 400000 in
/-- **The §2.2 plane equation pins `limitPeriod u`.** If two values give the same transported
plane `(leftEmbed ∘ chartL⁻¹)(untwist_u (paper graph))`, they are equal: the left embedding is
injective (`E.subtype ∘ leftMark`), the untwist is the shear `1 − nilMap K_u`, and the paper graph
determines its matrix.
Source: `printedUntwist_range`, `range_prod_injective`, `G34PhiAppendixCellPin.leftEmbed`. -/
theorem limitPeriod_unique (appendixPin : G34PhiAppendixCellPin slitPin curvePin) (u : Base)
    (Y Y' : Period)
    (h : ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 Y)).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 Y')).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap)) :
    Y = Y' := by
  have hinj : Function.Injective
      (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) := by
    have hl : Function.Injective appendixPin.leftEmbed :=
      (E).subtype_injective.comp appendixPin.leftMark.injective
    exact hl.comp (marked_root_limit_chart true).symm.injective
  have h1 := Submodule.map_injective_of_injective hinj h
  rw [printedUntwist_range, printedUntwist_range] at h1
  have h2 := range_prod_injective h1
  rw [sub_left_inj, wtr_toMat_eq_symm, wtr_toMat_eq_symm] at h2
  exact G34PlaneWitnessTop.ofMatL.symm.injective h2

/-- The §2.2 plane equation at every point of `V ∩ germ`, for a function `limitPeriod`
(the form of `amended_vhs_conjunct`'s conclusion). -/
def VhsPlaneEq (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (limitPeriod : Base → Period) : Prop :=
  ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
    ∀ (_ : ∀ j, 0 < ((⟨_, hscale u hu⟩ : boundary_punctured 17).val j).re),
    ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
        (MarkedFullSlitMarking.printedUntwist 1 c u)).map
      (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
    boundary_untwisted (D).variation (fun _ ↦ (D).reference)
      (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ E

theorem pos_of_mem_V {u : Base} (hu : u ∈ V) : ∀ j, 0 < (u j).re := hu.2

theorem scaled_pos (u : Base) (hu : u ∈ V) (j : Fin 17) :
    0 < (u j / ((D).radius : ℂ)).re := by
  rw [Complex.div_ofReal_re]
  exact div_pos (pos_of_mem_V hu j) (D).radius_pos

theorem zero_not_mem_V : (0 : Base) ∉ V := fun h ↦ by
  have := pos_of_mem_V h 0
  simp at this

set_option maxHeartbeats 400000 in
/-- **Agreement.** Any two functions meeting the §2.2 plane equation agree on `V ∩ germ`. So the
`limitPeriod` of any other construction (an analytic one from Schmid frames included) is the
pointwise one of `amended_vhs_conjunct` there.
Source: `limitPeriod_unique`. -/
theorem limitPeriod_eqOn (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (L L' : Base → Period)
    (hL : VhsPlaneEq slitPin curvePin appendixPin germ hscale L)
    (hL' : VhsPlaneEq slitPin curvePin appendixPin germ hscale L') :
    EqOn L L' (V ∩ (germ : Set Base)) := fun u hu ↦
  limitPeriod_unique slitPin curvePin appendixPin u (L u) (L' u)
    ((hL u hu (scaled_pos slitPin u hu.1)).trans (hL' u hu (scaled_pos slitPin u hu.1)).symm)

theorem isOpen_patch (germ : TopologicalSpace.Opens Base) : IsOpen (V ∩ (germ : Set Base)) :=
  (marked_smoothing_domain W).isOpen.inter germ.isOpen

set_option maxHeartbeats 400000 in
/-- Two functions meeting §2.2 have the same derivative on `V ∩ germ` (an open set on which they
agree). So the suppliers S1 and S3 below do not depend on which §2.2 function is used.
Source: `limitPeriod_eqOn`, `Filter.EventuallyEq.fderiv_eq`. -/
theorem limitPeriod_fderiv_eq (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (L L' : Base → Period)
    (hL : VhsPlaneEq slitPin curvePin appendixPin germ hscale L)
    (hL' : VhsPlaneEq slitPin curvePin appendixPin germ hscale L')
    (u : Base) (hu : u ∈ V ∩ (germ : Set Base)) :
    fderiv ℂ L u = fderiv ℂ L' u := by
  have hev : L =ᶠ[𝓝 u] L' :=
    Filter.eventually_of_mem ((isOpen_patch germ).mem_nhds hu)
      (limitPeriod_eqOn slitPin curvePin appendixPin germ hscale L L' hL hL')
  exact hev.fderiv_eq

end Pins

/-! ### Linear algebra: an equivalence through equal kernels -/

set_option maxHeartbeats 400000 in
/-- Two linear maps out of the same space with the same kernel, into spaces of the same finite
dimension, differ by a linear equivalence of the targets.
Source: `LinearMap.quotKerEquivRange`, `Submodule.exists_isCompl`,
`Submodule.prodEquivOfIsCompl`, `LinearEquiv.ofFinrankEq`. -/
theorem exists_equiv_comp_eq_of_ker_eq {X Y Z : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z]
    (f : X →ₗ[ℂ] Y) (g : X →ₗ[ℂ] Z) (hker : LinearMap.ker f = LinearMap.ker g)
    (hdim : Module.finrank ℂ Y = Module.finrank ℂ Z) :
    ∃ e : Y ≃ₗ[ℂ] Z, ∀ x, e (f x) = g x := by
  let φ : LinearMap.range f ≃ₗ[ℂ] LinearMap.range g :=
    (f.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans g.quotKerEquivRange
  have hφ (x : X) : φ ⟨f x, LinearMap.mem_range_self f x⟩ = ⟨g x, LinearMap.mem_range_self g x⟩ := by
    apply Subtype.ext
    simp only [φ, LinearEquiv.trans_apply, LinearMap.quotKerEquivRange_symm_apply_image,
      Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk]
    exact LinearMap.quotKerEquivRange_apply_mk g x
  obtain ⟨Cf, hCf⟩ := Submodule.exists_isCompl (LinearMap.range f)
  obtain ⟨Cg, hCg⟩ := Submodule.exists_isCompl (LinearMap.range g)
  have hC : Module.finrank ℂ Cf = Module.finrank ℂ Cg := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hCf
    have h2 := Submodule.finrank_add_eq_of_isCompl hCg
    rw [φ.finrank_eq] at h1
    omega
  let ψc : Cf ≃ₗ[ℂ] Cg := LinearEquiv.ofFinrankEq Cf Cg hC
  refine ⟨(Submodule.prodEquivOfIsCompl _ _ hCf).symm.trans
    ((φ.prodCongr ψc).trans (Submodule.prodEquivOfIsCompl _ _ hCg)), fun x ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hCf ⟨f x, LinearMap.mem_range_self f x⟩]
  simp only [LinearEquiv.prodCongr_apply, map_zero, hφ, Submodule.coe_prodEquivOfIsCompl',
    Submodule.coe_zero, add_zero]

/-! ### The chart at a paper-graph limit plane -/

set_option maxHeartbeats 400000 in
/-- If the limit plane is the image of a paper graph, a chart `Hom(F₀, V/F₀) ≃ Period` sends the
tangent vector of each printed logarithm to the flattened `Q_j`.
Source: `G34PlaneWitnessTop.modelChart`, `modelChart_tangentMap`, `mlog_eq_blockLog`. -/
theorem exists_chart_of_graph (F : Submodule ℂ Ambient) (A : Mat)
    (hF : (LinearMap.range ((Matrix.toLin' A).prod LinearMap.id)).map
      (marked_root_limit_chart true).symm.toLinearMap = F) :
    ∃ chart : (F →ₗ[ℂ] Ambient ⧸ F) ≃ₗ[ℂ] Period, ∀ j,
      chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c) F (Pi.single j 1)) =
        G34PlaneWitnessTop.ofMatL (printedQ j) := by
  subst hF
  rw [mlog_eq_blockLog]
  exact ⟨G34PlaneWitnessTop.modelChart A, G34PlaneWitnessTop.modelChart_tangentMap A printedQ⟩

/-! ### The derivative of the untwist shear -/

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem hasFDerivAt_ofMat_shear (u : Base) (hu : ∀ j, 0 < (u j).re) :
    HasFDerivAt (fun t ↦ G34PlaneWitnessTop.ofMatL (shearMat t))
      (G34PlaneWitnessTop.ofMatCL.comp (G34PlaneWitnessTop.dLimit printedQ u)) u := by
  have h := (G34PlaneWitnessTop.ofMatCL.hasFDerivAt
    (x := G34PlaneWitnessTop.limitMat 0 printedQ u)).comp u
      (G34PlaneWitnessTop.hasFDerivAt_limitMat 0 printedQ u hu)
  exact h

set_option maxHeartbeats 400000 in
/-- The derivative identity of §2.6 for `ψ = limitPeriod − K` near a positive point.
Source: `G34PlaneWitnessTop.dLimit_single`, `hasFDerivAt_ofMat_shear`. -/
theorem derivative_identity (L ψ : Base → Period) (u : Base) (hu : ∀ j, 0 < (u j).re)
    (hL : DifferentiableAt ℂ L u)
    (hψ : ψ =ᶠ[𝓝 u] fun t ↦ L t - G34PlaneWitnessTop.ofMatL (shearMat t)) (j : Fin 17) :
    fderiv ℂ L u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
      G34PlaneWitnessTop.ofMatL (printedQ j) +
        (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1) := by
  have hd : HasFDerivAt (fun t ↦ L t - G34PlaneWitnessTop.ofMatL (shearMat t))
      (fderiv ℂ L u - G34PlaneWitnessTop.ofMatCL.comp (G34PlaneWitnessTop.dLimit printedQ u)) u :=
    hL.hasFDerivAt.sub (hasFDerivAt_ofMat_shear u hu)
  rw [hψ.fderiv_eq, hd.fderiv]
  have hq := G34PlaneWitnessTop.dLimit_single printedQ u
    (G34PlaneWitnessTop.ne_zero_of_re_pos u hu) j
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    G34PlaneWitnessTop.ofMatCL_apply, smul_sub, ← map_smul, ← ContinuousLinearMap.map_smul, hq]
  abel


/-! ### A public copy of `PeriodMap`'s private `selected_limit_rank` -/

section LimitRank

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Copy of the private `selected_limit_rank_of_flat_action` (`PeriodMap.lean:382`), same
statement and proof.
Source: `marked_root_limit_projected_rank`, `marked_slit_rational_operator`. -/
theorem selected_limit_rank_of_flat_action_copy
    {U : TopologicalSpace.Opens Base} {select : marked_smoothing_domain U → PrintedCoverIndex}
    (data : MarkedDiagonalIntegralData U select)
    (leftMark : Ambient ≃ₗ[ℂ] (marked_diagonal_operator data).eigenspace root)
    (A : ∀ b, Module.End ℚ (data.variation.L.fiber b))
    (hflat : ∀ {b d} (p : Path.Homotopic.Quotient b d) x,
      data.variation.L.transport p (A b x) = A d (data.variation.L.transport p x))
    (hmark : ∀ b hb x, data.compare b hb (A b x) =
      ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (select ⟨_, data.chart_mem b hb⟩)).W.J (data.compare b hb x))
    (hunip : ∀ j, IsNilpotent
      ((boundary_monodromy data.variation (fun _ ↦ data.reference) j).toLinearMap - 1)) :
    let eig := (marked_diagonal_operator data).eigenspace root
    let embed := eig.subtype ∘ₗ leftMark.toLinearMap
    let plane := e1_limitHodge (marked_diagonal_variation data) data.reference 1
    Module.finrank ℂ (plane.comap embed) = 4 := by
  let eig := (marked_diagonal_operator data).eigenspace root
  let embed := eig.subtype ∘ₗ leftMark.toLinearMap
  let plane := e1_limitHodge (marked_diagonal_variation data) data.reference 1
  have hslit (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (x : data.variation.L.fiber b) :
      A b x = marked_slit_rational_operator data b hb x := by
    apply (data.compare b hb).injective
    unfold marked_slit_rational_operator
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact hmark b hb x
  have hcomm {b d : boundary_punctured 17} (p : Path.Homotopic.Quotient b d)
      (hb : ∀ j, 0 < (b.val j).re) (hd : ∀ j, 0 < (d.val j).re) (x : data.variation.L.fiber b) :
      data.variation.L.transport p (marked_slit_rational_operator data b hb x) =
        marked_slit_rational_operator data d hd (data.variation.L.transport p x) := by
    rw [← hslit b hb x, ← hslit d hd (data.variation.L.transport p x)]
    exact hflat p x
  obtain ⟨hprojection, hrank⟩ := marked_root_limit_projected_rank data
    (fun p x ↦ hcomm p data.reference_pos data.reference_pos x)
    (fun b hb ↦ ⟨RetainedSmoothingMarking.principalPath (fun _ ↦ data.reference) b,
      fun x ↦ hcomm _ data.reference_pos hb x⟩) hunip true
  change plane.map (marked_root_limit_projector data root) = plane ⊓ eig at hprojection
  have hinj : Function.Injective embed :=
    eig.subtype_injective.comp leftMark.injective
  have hrange : LinearMap.range embed = eig := by
    unfold embed
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]
  have he := (Submodule.equivMapOfInjective embed hinj (plane.comap embed)).finrank_eq
  rw [Submodule.map_comap_eq, hrange, inf_comm eig plane, ← hprojection] at he
  exact he.trans hrank

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Public copy of the private `selected_limit_rank` (`PeriodMap.lean:431`). Its statement there
reads, verbatim in `PeriodMap`'s notation:
`private theorem selected_limit_rank (leftMark : Ambient ≃ₗ[ℂ] E) (hunip : ∀ j, IsNilpotent
(T(j) - 1)) : Module.finrank ℂ ((limitPlane).comap ((E).subtype ∘ₗ leftMark.toLinearMap)) = 4`
with `slitPin` a section variable; the statement below is the same text in the same notations
(`limitPlane`, `E`, `T(j)` are defined here exactly as in `PeriodMap.lean:56-74`). Same proof.
Source: `PeriodMap.lean:431-436`; `selected_limit_rank_of_flat_action_copy`. -/
theorem selected_limit_rank_copy
    (leftMark : Ambient ≃ₗ[ℂ] E)
    (hunip : ∀ j, IsNilpotent (T(j) - 1)) :
    Module.finrank ℂ ((limitPlane).comap ((E).subtype ∘ₗ leftMark.toLinearMap)) = 4 := by
  obtain ⟨A, hflat, hmark⟩ := slitPin.flat_quadratic_action
  exact selected_limit_rank_of_flat_action_copy D leftMark A hflat hmark hunip

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- `limitPullback` has rank four, from Top's frame binders: unipotence comes from
`g34_retained_signed_actual_log` (as in `g34_actual_periodMap_of_premises`), the rank from
`selected_limit_rank_copy`.
Source: `g34_retained_signed_actual_log`, `selected_limit_rank_copy`. -/
theorem limitPullback_finrank (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j))) :
    Module.finrank ℂ appendixPin.limitPullback = 4 := by
  have hreturn := g34_retained_signed_actual_log slitPin curvePin appendixPin winding hWinding hdual
    hperiod hframe_compat_scalarExtension
  exact selected_limit_rank_copy slitPin appendixPin.leftMark fun j ↦ ⟨2, (hreturn j).1⟩

end LimitRank

/-! ### The limit plane is a paper-chart plane, from Top's frame binders -/

section OriginGraph

local notation "𝕂" => QuadraticAlgebra ℚ (-3) 0

set_option maxHeartbeats 400000 in
/-- `Σ_j X_j` is injective on `𝕂⁴`: for `y ≠ 0`, `x = (0, y)` is outside `I` and
`Σ_j β_j(x, x) = x̄ᵀ S (Σ_j N_j) x = 0`, against (H3) (`Σ_j β_j` definite on `V / I`).
Source: `g34b_h3` (G34 v1.5, Proof of Theorem A in §9 and Appendix A, as cited there). -/
theorem xsum_mulVec_eq_zero {y : Fin 4 → 𝕂} (h : (∑ j, g34b_X j) *ᵥ y = 0) : y = 0 := by
  by_contra hy
  obtain ⟨σ, -, -, hpos⟩ := g34b_h3.sign
  let x : Fin 4 ⊕ Fin 4 → 𝕂 := Sum.elim 0 y
  have hNx (j : Fin 17) : g34b_N j *ᵥ x = Sum.elim (g34b_X j *ᵥ y) 0 := by
    rw [g34b_N, Matrix.fromBlocks_mulVec]
    funext i
    cases i <;> simp [x]
  have hxI : x ∉ g34b_I g34b_N := by
    intro hx
    have hle : g34b_I g34b_N ≤
        LinearMap.ker (LinearMap.funLeft 𝕂 𝕂 (Sum.inr : Fin 4 → Fin 4 ⊕ Fin 4)) := by
      apply iSup_le
      rintro j _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      funext i
      simp [LinearMap.funLeft_apply, Matrix.toLin'_apply, g34b_N, Matrix.fromBlocks_mulVec]
    have h0 := LinearMap.mem_ker.mp (hle hx)
    apply hy
    funext i
    exact congrFun h0 i
  have h' : ∑ j, g34b_X j *ᵥ y = 0 := by
    rw [← Matrix.sum_mulVec]
    exact h
  have hsumN : ∑ j, g34b_N j *ᵥ x = 0 := by
    simp only [hNx]
    funext i
    cases i with
    | inl i =>
      rw [Finset.sum_apply]
      simp only [Sum.elim_inl]
      rw [← Finset.sum_apply, h']
      rfl
    | inr i => simp
  have hsum : ∑ j, g34b_beta g34b_S (g34b_N j) x x = 0 := by
    simp only [g34b_beta, ← Matrix.mulVec_mulVec, ← dotProduct_sum, ← Matrix.mulVec_sum, hsumN,
      Matrix.mulVec_zero, dotProduct_zero]
  have := hpos x hxI
  rw [hsum] at this
  simp at this

set_option maxHeartbeats 400000 in
/-- `Σ_j Q_j = 6 Σ_j X_j` is invertible over `ℂ`.
Source: `xsum_mulVec_eq_zero`, `Matrix.exists_mulVec_eq_zero_iff`, `RingHom.map_det`. -/
theorem sum_printedQ_det_ne : (∑ j, printedQ j).det ≠ 0 := by
  haveI : Fact (¬ IsSquare (-3 : ℚ)) := ⟨not_isSquare_of_neg (by norm_num)⟩
  have hdet : (∑ j, g34b_X j).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (xsum_mulVec_eq_zero hv)
  have hsum : ∑ j, printedQ j =
      ((markedRootPlumbingCenterOrder : ℕ) : ℂ) • hp_embed.mapMatrix (∑ j, g34b_X j) := by
    ext i k
    simp [printedQ, Matrix.sum_apply, Finset.mul_sum, map_sum]
  rw [hsum, Matrix.det_smul, ← RingHom.map_det]
  have hc : ((markedRootPlumbingCenterOrder : ℕ) : ℂ) ≠ 0 := by
    simp [markedRootPlumbingCenterOrder]
  exact mul_ne_zero (pow_ne_zero _ hc) ((map_ne_zero_iff _ hp_embed.injective).mpr hdet)

set_option maxHeartbeats 400000 in
/-- Every `(w, 0)` is in the range of `Σ_j M_j`.
Source: `mlog_eq_blockLog`, `sum_printedQ_det_ne`. -/
theorem inl_mem_range_sum_mlog (w : Block) :
    (Sum.elim w 0 : Ambient) ∈ LinearMap.range (Matrix.toLin' (∑ j, M(j))) := by
  have hM : ∑ j, M(j) = Matrix.fromBlocks 0 (∑ j, printedQ j) 0 0 := by
    rw [mlog_eq_blockLog]
    have h := G34PlaneWitnessTop.sum_smul_blockLog printedQ (fun _ ↦ 1)
    simp only [one_smul] at h
    exact h
  let K := ∑ j, printedQ j
  have hK : IsUnit K.det := isUnit_iff_ne_zero.mpr sum_printedQ_det_ne
  refine ⟨Sum.elim 0 (K⁻¹ *ᵥ w), ?_⟩
  rw [hM, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec]
  funext i
  cases i <;> simp [K, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK]

/-- Copy of the private `sum_log_intertwines` (`PeriodMap.lean:441`), same statement and proof. -/
theorem sum_log_intertwines_copy
    {K : Type*} [AddCommGroup K] [Module ℂ K]
    (embed : Ambient →ₗ[ℂ] K) (matrix : Fin 17 → Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ)
    (log : Fin 17 → Module.End ℂ K)
    (hlog : ∀ j, (log j).comp embed = -(embed.comp (Matrix.toLin' (matrix j))))
    (x : Ambient) :
    embed (Matrix.toLin' (∑ j, matrix j) x) = (-1 : ℂ) • (∑ j, log j) (embed x) := by
  have hj (j : Fin 17) : embed (Matrix.toLin' (matrix j) x) = -(log j (embed x)) := by
    have heq : log j (embed x) = -(embed (Matrix.toLin' (matrix j) x)) :=
      congrArg (fun f : Ambient →ₗ[ℂ] K ↦ f x) (hlog j)
    exact neg_eq_iff_eq_neg.mp heq.symm
  rw [neg_one_smul]
  calc
    embed (Matrix.toLin' (∑ j, matrix j) x) = ∑ j, embed (Matrix.toLin' (matrix j) x) := by
      simp only [map_sum, LinearMap.sum_apply]
    _ = ∑ j, -(log j (embed x)) := Finset.sum_congr rfl fun j _ ↦ hj j
    _ = -((∑ j, log j) (embed x)) := by
      rw [LinearMap.sum_apply, Finset.sum_neg_distrib]

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The limit plane is a paper-chart plane, at Top's constants.** From Top's frame binders,
`limitPullback = chartL⁻¹ (paper graph of A₀)` for some `A₀`: it has rank four
(`limitPullback_finrank`) and misses `chartL⁻¹ (Block₁ × 0)`, because that lies in the range of
`Σ_j M_j` (`inl_mem_range_sum_mlog`) and `limitPullback ⊓ range (Σ_j M_j) = ⊥` (`hTate`, derived
here as in `g34_actual_periodMap_of_premises`: Schmid's Theorem 6.16 through
`e1_limitHodge_inf_range_weightOne`).
Source: `PeriodMap.lean:866-877` (the `hTate` step, copied), `limitPullback_finrank`,
`exists_paperGraph_of_disjoint`; G34 v1.5, §8.2, l.501 (`F¹₀ ∩ I_ℂ = 0`), checked against source. -/
theorem limitPullback_eq_paperGraph (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j))) :
    ∃ A₀ : Mat, (LinearMap.range ((Matrix.toLin' A₀).prod LinearMap.id)).map
      (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback := by
  have hreturn := g34_retained_signed_actual_log slitPin curvePin appendixPin winding hWinding hdual
    hperiod hframe_compat_scalarExtension
  have hunip : ∀ j, IsNilpotent (T(j) - 1) := fun j ↦ ⟨2, (hreturn j).1⟩
  have hlog (j : Fin 17) := (hreturn j).2
  let N := (e1_N (marked_diagonal_variation D) (D).reference).baseChange ℂ
  let log := fun j : Fin 17 ↦ (e1_monodromyLog (T(j))).baseChange ℂ
  have hdiag : N = ∑ j, log j :=
    (congrArg (fun T ↦ T.baseChange ℂ)
      (boundary_diagonal_N (D).variation (D).weight_one (D).effective (D).reference hunip)).trans
        (map_sum (Module.End.baseChangeHom ℚ ℂ _) _ _)
  have hsum (x : Ambient) : appendixPin.leftEmbed (Matrix.toLin' (∑ j, M(j)) x) =
      (-1 : ℂ) • N (appendixPin.leftEmbed x) := by
    rw [hdiag]
    exact sum_log_intertwines_copy appendixPin.leftEmbed (g34b_Mlog hp_embed 1 c) log hlog x
  have hTate : appendixPin.limitPullback ⊓ LinearMap.range (Matrix.toLin' (∑ j, M(j))) = ⊥ := by
    obtain ⟨hw, heff, hlat⟩ := marked_diagonal_integral_vhs D
    exact boundary_summand_inf_range limitPlane N
      (e1_limitHodge_inf_range_weightOne _ _ hw heff hlat)
      appendixPin.leftEmbed ((E).subtype_injective.comp appendixPin.leftMark.injective)
      _ (-1) hsum
  have hrank := limitPullback_finrank slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension
  let S := appendixPin.limitPullback.map (marked_root_limit_chart true).toLinearMap
  have hS : Disjoint S (LinearMap.range (LinearMap.inl ℂ Block Block)) := by
    rw [Submodule.disjoint_def]
    rintro v ⟨w, hw, rfl⟩ ⟨a, ha⟩
    have hw' : w = Sum.elim a 0 := by
      have h1 := congrArg (marked_root_limit_chart true).symm ha
      simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.inl_apply] at h1
      rw [← h1, G34PlaneWitnessTop.chart_symm_apply]
    have hmem : w ∈ appendixPin.limitPullback ⊓ LinearMap.range (Matrix.toLin' (∑ j, M(j))) :=
      ⟨hw, hw' ▸ inl_mem_range_sum_mlog a⟩
    rw [hTate, Submodule.mem_bot] at hmem
    simp [hmem]
  have hdim : Module.finrank ℂ S = Module.finrank ℂ Block := by
    rw [LinearEquiv.finrank_map_eq, hrank, Module.finrank_fin_fun]
  obtain ⟨T, hT⟩ := G34PlaneAmendmentJointWitness.exists_paperGraph_of_disjoint S hS hdim
  refine ⟨LinearMap.toMatrix' T, ?_⟩
  rw [Matrix.toLin'_toMatrix']
  change (paperGraph T).map _ = _
  rw [← hT, ← Submodule.map_comp]
  have hid : (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
      (marked_root_limit_chart true).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    simp
  rw [hid, Submodule.map_id]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **`chart`, `columns`, `hcolumns`, `hcolumns_zero` and §2.7 outright, at Top's constants.**
From Top's frame binders only: a `chart` of `Hom(limitPullback, Ambient / limitPullback)` and
constant `columns j :≡ Q_j` with every one of these conjuncts, in the texts of
`AmendedTopBinders`.
Source: `limitPullback_eq_paperGraph`, `exists_chart_of_graph`, `flattenGraph_Mblock`. -/
theorem columns_chart_outright (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (germ : TopologicalSpace.Opens Base) :
    ∃ (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
      (columns : Fin 17 → Base → Period),
      (∀ j, ContinuousAt (columns j) 0) ∧
      (∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c)
        appendixPin.limitPullback (Pi.single j 1))) ∧
      (∀ u ∈ V ∩ (germ : Set Base), ∀ j, columns j u = flattenGraph (Mblock(j))) := by
  obtain ⟨A₀, hA₀⟩ := limitPullback_eq_paperGraph slitPin curvePin appendixPin winding hWinding
    hdual hperiod hframe_compat_scalarExtension
  obtain ⟨chart, hchart⟩ := exists_chart_of_graph appendixPin.limitPullback A₀ hA₀
  exact ⟨chart, fun j _ ↦ G34PlaneWitnessTop.ofMatL (printedQ j), fun j ↦ continuousAt_const,
    fun j ↦ (hchart j).symm, fun u _ j ↦ (flattenGraph_Mblock j).symm⟩

end OriginGraph

/-! ### The value at `0`: the limit identification (U7) from continuity -/

section LimitValue

set_option maxHeartbeats 400000 in
/-- A vector family that lies eventually in `G x` and converges has its limit in the limit
subspace. The single-vector form of the Cramer argument of `e1bor_subspaceTendsto_le` (same
proof, with the second frame replaced by one vector family).
Source: `e1bor_subspaceTendsto_le` (Griffiths--Harris, *Principles of Algebraic Geometry*,
ch. 1, §5). -/
theorem mem_of_subspaceTendsto {ι Hs : Type*} [AddCommGroup Hs] [Module ℂ Hs] [Module.Finite ℂ Hs]
    {G : ι → Submodule ℂ Hs} {l : Filter ι} [l.NeBot] {A : Submodule ℂ Hs}
    (hA : e1_SubspaceTendsto G l A) (v : ι → Hs) (vlim : Hs) (hv : ∀ᶠ x in l, v x ∈ G x)
    (ht : Tendsto (fun x ↦ d1_coord Hs (v x)) l (𝓝 (d1_coord Hs vlim))) : vlim ∈ A := by
  classical
  obtain ⟨r, σ, σlim, hli, hspA, hevA, htA⟩ := hA
  obtain ⟨A', hAA'⟩ := Submodule.exists_isCompl A
  set k := Module.finrank ℂ A'
  set u : Fin k → Hs := fun i ↦ (Module.finBasis ℂ A' i : Hs)
  have huli : LinearIndependent ℂ u :=
    (Module.finBasis ℂ A').linearIndependent.map' A'.subtype (Submodule.ker_subtype A')
  have husp : Submodule.span ℂ (Set.range u) = A' := by
    have : Set.range u = A'.subtype '' Set.range (Module.finBasis ℂ A') := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, (Module.finBasis ℂ A').span_eq, Submodule.map_top,
      Submodule.range_subtype]
  set βlim : Fin r ⊕ Fin k → Hs := Sum.elim σlim u
  have hβli : LinearIndependent ℂ βlim :=
    hli.sum_type huli (by rw [hspA, husp]; exact hAA'.disjoint)
  have hβsp : ⊤ ≤ Submodule.span ℂ (Set.range βlim) := by
    rw [Set.Sum.elim_range, Submodule.span_union, hspA, husp, hAA'.sup_eq_top]
  have hcard : r + k = Module.finrank ℂ Hs := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hAA'
    have h2 : Module.finrank ℂ A = r := by
      rw [← hspA, finrank_span_eq_card hli, Fintype.card_fin]
    omega
  set eqv : Fin (Module.finrank ℂ Hs) ≃ Fin r ⊕ Fin k :=
    (finCongr hcard.symm).trans finSumFinEquiv.symm
  set e : Module.Basis (Fin r ⊕ Fin k) ℂ Hs := (Module.finBasis ℂ Hs).reindex eqv
  have he : ∀ v i, e.equivFun v i = d1_coord Hs v (eqv.symm i) := fun v i ↦ by
    simp [e, d1_coord, Module.Basis.equivFun_apply]
  have hcoord : ∀ {φ : ι → Hs} {w : Hs}, Tendsto (fun x ↦ d1_coord Hs (φ x)) l (𝓝 (d1_coord Hs w)) →
      Tendsto (fun x ↦ e.equivFun (φ x)) l (𝓝 (e.equivFun w)) := by
    intro φ w h
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simp only [he]
    exact ((continuous_apply _).tendsto _).comp h
  set β : ι → Fin r ⊕ Fin k → Hs := fun x ↦ Sum.elim (fun i ↦ σ i x) u
  have hβt : ∀ i, Tendsto (fun x ↦ e.equivFun (β x i)) l (𝓝 (e.equivFun (βlim i))) := by
    rintro (i | i)
    · exact hcoord (htA i)
    · exact tendsto_const_nhds
  have hDlim : e.det βlim ≠ 0 :=
    ((Module.Basis.is_basis_iff_det e).mp ⟨hβli, eq_top_iff.mpr hβsp⟩).ne_zero
  have hzero : ∀ i : Fin k, e.det (Function.update βlim (Sum.inr i) vlim) = 0 := by
    intro i
    have ht' : Tendsto (fun x ↦ e.det (Function.update (β x) (Sum.inr i) (v x))) l
        (𝓝 (e.det (Function.update βlim (Sum.inr i) vlim))) := by
      refine e1bor_tendsto_det e fun i' ↦ ?_
      by_cases hi : i' = Sum.inr i
      · subst hi; simpa using hcoord ht
      · simpa [Function.update_of_ne hi] using hβt i'
    have hD : ∀ᶠ x in l, e.det (β x) ≠ 0 :=
      (e1bor_tendsto_det e hβt).eventually (isOpen_ne.mem_nhds hDlim)
    have hev : ∀ᶠ x in l, e.det (Function.update (β x) (Sum.inr i) (v x)) = 0 := by
      filter_upwards [hD, hevA, hv] with x hx hxA hxB
      have hbasis := (Module.Basis.is_basis_iff_det e).mpr (isUnit_iff_ne_zero.mpr hx)
      set Bx := Module.Basis.mk hbasis.1 (eq_top_iff.mp hbasis.2)
      have hmem : v x ∈ Submodule.span ℂ (Set.range fun i ↦ σ i x) := by
        rw [hxA]; exact hxB
      have hkey : ∀ w ∈ Submodule.span ℂ (Set.range fun i ↦ σ i x),
          Bx.repr w (Sum.inr i) = 0 := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨i', rfl⟩ := h
          have : (fun i ↦ σ i x) i' = Bx (Sum.inl i') :=
            (congrFun (Module.Basis.coe_mk hbasis.1 (eq_top_iff.mp hbasis.2)) (Sum.inl i')).symm
          rw [this, Module.Basis.repr_self, Finsupp.single_apply, if_neg (by simp)]
        | zero => simp
        | add _ _ _ _ ha hb => simp [ha, hb]
        | smul _ _ _ h => simp [h]
      have := congrArg (fun f ↦ f (v x))
        (e.det_smul_mk_coord_eq_det_update hbasis.1 (eq_top_iff.mp hbasis.2) (Sum.inr i))
      simp only [MultilinearMap.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.coord_apply] at this
      calc _ = e.det (β x) * Bx.repr (v x) (Sum.inr i) := this.symm
        _ = 0 := by rw [hkey _ hmem, mul_zero]
    exact tendsto_nhds_unique ht' (tendsto_const_nhds.congr' (hev.mono fun x hx ↦ hx.symm))
  set Bl := Module.Basis.mk hβli hβsp
  have hcoef : ∀ i : Fin k, Bl.repr vlim (Sum.inr i) = 0 := by
    intro i
    have := congrArg (fun f ↦ f vlim) (e.det_smul_mk_coord_eq_det_update hβli hβsp (Sum.inr i))
    simp only [MultilinearMap.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply] at this
    exact (mul_eq_zero.mp (this.trans (hzero i))).resolve_left hDlim
  have hsum := Bl.sum_repr vlim
  rw [Fintype.sum_sum_type] at hsum
  simp only [hcoef, zero_smul, Finset.sum_const_zero, add_zero] at hsum
  rw [← hspA, ← hsum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
  simp [Bl, βlim]

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The limit identification at `0` (unit U7), from continuity.** If `g` is continuous at `0` and
equals `limitPeriod − K` on `V ∩ germ` near `0`, then the paper plane of `g 0` is carried onto
`limitPullback`. Route: along the diagonal ray `u_j = r e^{-2π s}` (`s → ∞`, inside `V ∩ germ`), the
plane of `g u` is the untwisted VHS plane `⊓ E` at the principal lift, which is the diagonal
`e1_untwisted` (`boundary_diagonal_untwisted`), whose limit is `limitPlane`
(`e1_limitHodge_tendsto_weightOne`). Limits of members are members (`mem_of_subspaceTendsto`), so
the plane of `g 0` lies in `limitPullback`, and both have rank four. Source: Schmid, Invent. Math.
22 (1973), (4.12), p. 233 (citation not checked against the text), through
`e1_limitHodge_tendsto_weightOne`; `boundary_diagonal_untwisted`; `limitPullback_finrank`. -/
theorem origin_of_continuous (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (L : Base → Period) (hL : VhsPlaneEq slitPin curvePin appendixPin germ hscale L)
    (hunip : ∀ j, IsNilpotent (T(j) - 1))
    (hrank : Module.finrank ℂ appendixPin.limitPullback = 4)
    (g : Base → Period) (hg : ContinuousAt g 0)
    (hgL : ∀ᶠ u in 𝓝 0, u ∈ V ∩ (germ : Set Base) →
      g u = L u - G34PlaneWitnessTop.ofMatL (shearMat u)) :
    (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (g 0))).prod LinearMap.id)).map
      (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback := by
  classical
  let m : ℝ → ℝ := fun s ↦ max s 1
  have hm (s : ℝ) : 0 < m s := lt_of_lt_of_le one_pos (le_max_right s 1)
  let ray : ℝ → ℍ := fun s ↦ ⟨(m s : ℂ) * Complex.I, by simpa using hm s⟩
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono (fun s ↦ le_max_left s 1) tendsto_id
  have hray : Tendsto ray atTop UpperHalfPlane.atImInfty := by
    refine tendsto_comap_iff.mpr ?_
    refine tendsto_atTop_mono (fun s ↦ ?_) hmt
    change m s ≤ ((m s : ℂ) * Complex.I).im
    simp
  let x : ℝ → ℝ := fun s ↦ Real.exp (-(2 * Real.pi * m s))
  have hq (s : ℝ) : ((e1_cover (ray s) : e1_punctured) : ℂ) = (x s : ℂ) := by
    change Function.Periodic.qParam 1 ((m s : ℂ) * Complex.I) = _
    rw [Function.Periodic.qParam, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * (m s : ℂ)) * Complex.I_sq
  have hr0 : ((D).radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D).radius_pos.ne'
  let pt : ℝ → Base := fun s _ ↦ ((D).radius : ℂ) * (x s : ℂ)
  have hx0 : Tendsto x atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hmt.const_mul_atTop (by positivity))
  have hpt : Tendsto pt atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun _ ↦ ?_
    have h := ((Complex.continuous_ofReal.tendsto 0).comp hx0).const_mul ((D).radius : ℂ)
    simpa using h
  have hW : (0 : Base) ∈ (W : Set Base) := retained_smoothing_at_degeneration.1
  have hptS : ∀ᶠ s in atTop, pt s ∈ V ∩ (germ : Set Base) := by
    filter_upwards [hpt.eventually ((W).isOpen.mem_nhds hW),
      hpt.eventually (germ.isOpen.mem_nhds hgerm)] with s hsW hsg
    refine ⟨⟨hsW, fun j ↦ ?_⟩, hsg⟩
    change 0 < (((D).radius : ℂ) * (x s : ℂ)).re
    rw [Complex.re_ofReal_mul, Complex.ofReal_re]
    exact mul_pos (D).radius_pos (Real.exp_pos _)
  have hlift (s : ℝ) (h : (fun j ↦ pt s j / ((D).radius : ℂ)) ∈ boundary_punctured 17) :
      boundary_principalLift ⟨_, h⟩ = fun _ ↦ ray s := by
    funext j
    apply UpperHalfPlane.ext
    change Function.Periodic.invQParam 1 (((D).radius : ℂ) * (x s : ℂ) / ((D).radius : ℂ)) =
      (m s : ℂ) * Complex.I
    rw [mul_div_cancel_left₀ _ hr0, Function.Periodic.invQParam, Complex.ofReal_exp,
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [div_mul_eq_mul_div, div_eq_iff (by simp [hpi, Complex.I_ne_zero])]
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ) * (m s : ℂ))) * Complex.I_sq
  have huntw (s : ℝ) (h : (fun j ↦ pt s j / ((D).radius : ℂ)) ∈ boundary_punctured 17) :
      boundary_untwisted (D).variation (fun _ ↦ (D).reference) (boundary_principalLift ⟨_, h⟩) 1 =
        e1_untwisted (marked_diagonal_variation D) (D).reference (ray s) 1 := by
    rw [hlift s h]
    exact boundary_diagonal_untwisted (D).variation (D).weight_one (D).effective (D).reference
      (ray s) hunip 1
  obtain ⟨hw, heff, hlat⟩ := marked_diagonal_integral_vhs D
  have hT1 : e1_SubspaceTendsto
      (fun s ↦ e1_untwisted (marked_diagonal_variation D) (D).reference (ray s) 1) atTop
      (limitPlane) := by
    obtain ⟨r, σ, σlim, hli, hsp, hev, ht⟩ :=
      e1_limitHodge_tendsto_weightOne (marked_diagonal_variation D) (D).reference hw heff hlat 1
    exact ⟨r, fun i s ↦ σ i (ray s), σlim, hli, hsp, hray.eventually hev, fun i ↦ (ht i).comp hray⟩
  have hle : (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (g 0))).prod LinearMap.id)).map
      (marked_root_limit_chart true).symm.toLinearMap ≤ appendixPin.limitPullback := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    let Θ0 : Period →ₗ[ℂ] Block :=
      { toFun := fun p ↦ wtr_toMat 4 p *ᵥ y
        map_add' := fun p q ↦ by
          simp only [wtr_toMat_eq_symm, map_add, Matrix.add_mulVec]
        map_smul' := fun a p ↦ by
          simp only [wtr_toMat_eq_symm, map_smul, Matrix.smul_mulVec, RingHom.id_apply] }
    let Ψ := (d1_coord ((marked_diagonal_variation D).L.cFiber (e1_cover (D).reference))).toLinearMap ∘ₗ
      appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
        LinearMap.inl ℂ Block Block
    let cst := d1_coord ((marked_diagonal_variation D).L.cFiber (e1_cover (D).reference))
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm ((0 : Block), y)))
    have hF (p : Period) : d1_coord ((marked_diagonal_variation D).L.cFiber (e1_cover (D).reference))
        (appendixPin.leftEmbed ((marked_root_limit_chart true).symm
          (((Matrix.toLin' (wtr_toMat 4 p)).prod LinearMap.id) y))) = (Ψ ∘ₗ Θ0) p + cst := by
      have hsplit : ((Matrix.toLin' (wtr_toMat 4 p)).prod LinearMap.id) y =
          LinearMap.inl ℂ Block Block (Θ0 p) + ((0 : Block), y) := by
        refine Prod.ext ?_ ?_ <;> simp [Θ0, Matrix.toLin'_apply]
      rw [hsplit, map_add, map_add, map_add]
      rfl
    rw [G34PhiAppendixCellPin.limitPullback, Submodule.mem_comap]
    refine mem_of_subspaceTendsto hT1
      (fun s ↦ appendixPin.leftEmbed ((marked_root_limit_chart true).symm
        (((Matrix.toLin' (wtr_toMat 4 (g (pt s)))).prod LinearMap.id) y))) _ ?_ ?_
    · filter_upwards [hptS, hpt.eventually hgL] with s hs hgs
      have hge := hgs hs
      have hpos : ∀ j, 0 < ((⟨_, hscale _ hs⟩ : boundary_punctured 17).val j).re :=
        fun j ↦ scaled_pos slitPin _ hs.1 j
      have hplane := hL (pt s) hs hpos
      rw [← huntw s (hscale _ hs)]
      have hgraph : LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (g (pt s)))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (L (pt s)))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 c (pt s)) := by
        rw [printedUntwist_range, hge, wtr_toMat_eq_symm, wtr_toMat_eq_symm, map_sub,
          LinearEquiv.symm_apply_apply]
      have hmem : appendixPin.leftEmbed ((marked_root_limit_chart true).symm
          (((Matrix.toLin' (wtr_toMat 4 (g (pt s)))).prod LinearMap.id) y)) ∈
          boundary_untwisted (D).variation (fun _ ↦ (D).reference)
            (boundary_principalLift ⟨_, hscale _ hs⟩) 1 ⊓ E := by
        rw [← hplane, ← hgraph]
        exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ y)
      exact hmem.1
    · have hcont : Continuous fun p : Period ↦ (Ψ ∘ₗ Θ0) p + cst :=
        (LinearMap.continuous_of_finiteDimensional _).add continuous_const
      have h := (hcont.tendsto (g 0)).comp (hg.tendsto.comp hpt)
      have e1 : (fun s ↦ d1_coord ((marked_diagonal_variation D).L.cFiber (e1_cover (D).reference))
          (appendixPin.leftEmbed ((marked_root_limit_chart true).symm
            (((Matrix.toLin' (wtr_toMat 4 (g (pt s)))).prod LinearMap.id) y)))) =
          (fun p : Period ↦ (Ψ ∘ₗ Θ0) p + cst) ∘ g ∘ pt := funext fun s ↦ hF (g (pt s))
      rw [e1]
      convert h using 2
      exact hF (g 0)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [hrank, LinearEquiv.finrank_map_eq, LinearMap.finrank_range_of_inj
    (fun a b hab ↦ congrArg Prod.snd hab), Module.finrank_fin_fun]

end LimitValue

/-! ### The reduction -/

section Reduction

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

/-- The three analytic inputs the amended conjuncts §2.3–2.7 need from a function `limitPeriod`
meeting §2.2, none of them an amended conjunct:
* (S1) `limitPeriod` is differentiable on `V ∩ germ` (holomorphy of the untwisted VHS plane off the
  divisor, read in the paper chart);
* (S2) `limitPeriod − K_u` agrees near `0` on `V ∩ germ` with a function `g` analytic at `0`
  (Schmid's extension of the untwisted period across the divisor). The value of `g 0` is not
  part of S2: `origin_of_continuous` identifies its plane with `limitPullback` from continuity;
* (S3) `d period` and `d limitPeriod` have the same kernel on `V ∩ germ` (the chart change between
  the retained marking and the slit marking is a local biholomorphism).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, l.494 (ψ holomorphic on the polydisc) and
l.509 (the paper chart), checked against source; Schmid, Invent. Math. 22
(1973), (4.12), p. 233 (citation not checked against the text). -/
def LimitPeriodSuppliers (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (period : Base → Period) (germ : TopologicalSpace.Opens Base) (limitPeriod : Base → Period) :
    Prop :=
  (∀ u ∈ V ∩ (germ : Set Base), DifferentiableAt ℂ limitPeriod u) ∧
  (∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
    (∀ᶠ u in 𝓝 0, u ∈ V ∩ (germ : Set Base) →
      g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (shearMat u))) ∧
  (∀ u ∈ V ∩ (germ : Set Base),
    LinearMap.ker (fderiv ℂ period u : Base →ₗ[ℂ] Period) =
      LinearMap.ker (fderiv ℂ limitPeriod u : Base →ₗ[ℂ] Period))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **§2.3–2.7 from the suppliers.** For a function `limitPeriod` meeting `LimitPeriodSuppliers`,
and given that the plane of every such `g` at `0` is `limitPullback` (`hval`, supplied by
`origin_of_continuous`), the witnesses `ψ := limitPeriod − K` on `V ∩ germ` (and `g` elsewhere), `columns j :≡ Q_j`, `chart`
from the paper-graph limit plane and `e u` from the equal kernels satisfy every amended conjunct
§2.3–2.7 together with `hψ`, `hcolumns` and `hcolumns_zero`, in the texts of `AmendedTopBinders`.
Source: `printedUntwist_range`, `exists_chart_of_graph`, `derivative_identity`,
`exists_equiv_comp_eq_of_ker_eq`, `flattenGraph_Mblock`. -/
theorem conjuncts_of_suppliers (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (period : Base → Period) (germ : TopologicalSpace.Opens Base) (limitPeriod : Base → Period)
    (hS : LimitPeriodSuppliers slitPin curvePin appendixPin period germ limitPeriod)
    (hval : ∀ g : Base → Period, ContinuousAt g 0 →
      (∀ᶠ u in 𝓝 0, u ∈ V ∩ (germ : Set Base) →
        g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (shearMat u)) →
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (g 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback) :
    ∃ (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      AnalyticAt ℂ ψ 0 ∧
      (∀ u ∈ V ∩ (germ : Set Base),
        LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 c u)) ∧
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback) ∧
      (∀ j, ContinuousAt (columns j) 0) ∧
      (∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c)
        appendixPin.limitPullback (Pi.single j 1))) ∧
      (∀ u ∈ V ∩ (germ : Set Base), ∀ j, columns j u = flattenGraph (Mblock(j))) ∧
      (∀ u ∈ V ∩ (germ : Set Base), ∀ v,
        e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v) ∧
      (∀ u ∈ V ∩ (germ : Set Base),
        LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 c u) →
        ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
          flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1)) := by
  classical
  obtain ⟨hdiff, ⟨g, hg, hgL⟩, hker⟩ := hS
  have hg0 := hval g hg.continuousAt hgL
  let S : Set Base := V ∩ (germ : Set Base)
  let ψ : Base → Period := fun u ↦
    if u ∈ S then limitPeriod u - G34PlaneWitnessTop.ofMatL (shearMat u) else g u
  have hψS (u : Base) (hu : u ∈ S) :
      ψ u = limitPeriod u - G34PlaneWitnessTop.ofMatL (shearMat u) := if_pos hu
  have hψ0 : ψ 0 = g 0 := if_neg fun h ↦ zero_not_mem_V h.1
  obtain ⟨chart, hchart⟩ := exists_chart_of_graph appendixPin.limitPullback _ hg0
  have hdim : Module.finrank ℂ Period = Module.finrank ℂ Period := rfl
  let e : Base → Period ≃ₗ[ℂ] Period := fun u ↦
    if h : u ∈ S then
      (exists_equiv_comp_eq_of_ker_eq (fderiv ℂ period u : Base →ₗ[ℂ] Period)
        (fderiv ℂ limitPeriod u : Base →ₗ[ℂ] Period) (hker u h) hdim).choose
    else LinearEquiv.refl ℂ Period
  have hgraph : ∀ u ∈ S,
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u) := by
    intro u hu
    rw [printedUntwist_range, hψS u hu, wtr_toMat_eq_symm, wtr_toMat_eq_symm, map_sub,
      LinearEquiv.symm_apply_apply]
  refine ⟨chart, ψ, fun j _ ↦ G34PlaneWitnessTop.ofMatL (printedQ j), e, ?_, hgraph, ?_,
    fun j ↦ continuousAt_const, fun j ↦ (hchart j).symm, fun u _ j ↦ (flattenGraph_Mblock j).symm,
    ?_, ?_⟩
  · refine hg.congr ?_
    filter_upwards [hgL] with u hu
    by_cases h : u ∈ S
    · rw [hψS u h, hu h]
    · exact (if_neg h).symm
  · rw [hψ0]
    exact hg0
  · intro u hu v
    have heu : e u = (exists_equiv_comp_eq_of_ker_eq (fderiv ℂ period u : Base →ₗ[ℂ] Period)
        (fderiv ℂ limitPeriod u : Base →ₗ[ℂ] Period) (hker u hu) hdim).choose := dif_pos hu
    rw [heu]
    exact (exists_equiv_comp_eq_of_ker_eq (fderiv ℂ period u : Base →ₗ[ℂ] Period)
      (fderiv ℂ limitPeriod u : Base →ₗ[ℂ] Period) (hker u hu) hdim).choose_spec v
  · intro u hu _ j
    have hev : ψ =ᶠ[𝓝 u] fun t ↦ limitPeriod t - G34PlaneWitnessTop.ofMatL (shearMat t) :=
      Filter.eventually_of_mem ((isOpen_patch germ).mem_nhds hu) fun t ht ↦ hψS t ht
    rw [flattenGraph_Mblock]
    exact derivative_identity limitPeriod ψ u (pos_of_mem_V hu.1) (hdiff u hu) hev j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **(B) reduced to named suppliers, at Top's constants.** Hypotheses: Top's model-side binders as
written (`hWinding`, `hdual`, `hperiod`, `hframe_compat_scalarExtension`, `hJ`, `hpol`, `mapsTo`,
`filtration_eq`, `hgerm`, `hCor47`, `han`, `hscale`, `hperiod_compat_marking`, over Top's bound data), and
the suppliers S1–S3 for every function meeting the §2.2 plane equation (by `limitPeriod_eqOn`
and `limitPeriod_fderiv_eq` they are properties of Top's data, not of a choice). Conclusion: there
exist `limitPeriod`, `chart`, `ψ`, `columns`, `e` with `AmendedTopBinders`, every conjunct
§2.2–2.7 included. The §2.2 conjunct comes from `amended_vhs_conjunct`; no amended conjunct and
not the BEFORE `hperiod_compat_vhs` is assumed. The rank at `t₀` is not used. The value of `ψ 0`
(§2.4) is not a supplier: it comes from continuity (`origin_of_continuous`).
Source: `G34PlaneTransversalActual.amended_vhs_conjunct`, `conjuncts_of_suppliers`,
`origin_of_continuous`, `limitPullback_finrank`; G34 v1.5,
§8.2, Proposition 8.5 and l.494, l.509 (checked against source). -/
theorem amended_completion_of_suppliers (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction mark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hCor47 : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb))
    (hsuppliers : ∀ limitPeriod : Base → Period,
      VhsPlaneEq slitPin curvePin appendixPin germ hscale limitPeriod →
        LimitPeriodSuppliers slitPin curvePin appendixPin period germ limitPeriod) :
    ∃ (limitPeriod : Base → Period)
      (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders slitPin curvePin appendixPin winding seed mark
        period limitPeriod positiveMark principalPath germ chart ψ columns e := by
  obtain ⟨L, hL⟩ := G34PlaneTransversalActual.amended_vhs_conjunct slitPin curvePin appendixPin
    winding hWinding hdual hperiod hframe_compat_scalarExtension seed mark hpol period mapsTo
    filtration_eq germ hscale
  have hreturn := g34_retained_signed_actual_log slitPin curvePin appendixPin winding hWinding hdual
    hperiod hframe_compat_scalarExtension
  have hunip : ∀ j, IsNilpotent (T(j) - 1) := fun j ↦ ⟨2, (hreturn j).1⟩
  have hrank := limitPullback_finrank slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension
  obtain ⟨chart, ψ, columns, e, hψ, hgraph, horigin, hcol, hcol0, hmotion, he, hderiv⟩ :=
    conjuncts_of_suppliers slitPin curvePin appendixPin period germ L (hsuppliers L hL)
      fun g hg hgL ↦ origin_of_continuous slitPin curvePin appendixPin germ hgerm hscale L hL hunip
        hrank g hg hgL
  exact ⟨L, chart, ψ, columns, e, hWinding, hdual, hperiod, hframe_compat_scalarExtension, hJ, hpol,
    mapsTo, filtration_eq, hgerm, hCor47, han, hψ, hscale, hperiod_compat_marking,
    fun u hu hb _ ↦ hL u hu hb, hgraph, horigin, hcol, hcol0, hmotion, he, hderiv⟩

set_option maxHeartbeats 400000 in
/-- `Q_0 ≠ 0`: `X_0` is invertible (explicit inverse `g34b_X₀inv_found`).
Source: `g34b_X₀_mul_inv_found` (copy of `HodgeLean.Papers.g34b_X₀_mul_inv_aux`). -/
theorem printedQ_zero_ne : printedQ 0 ≠ 0 := by
  intro h
  have hc : ((markedRootPlumbingCenterOrder : ℕ) : ℂ) ≠ 0 := by
    simp [markedRootPlumbingCenterOrder]
  have hX : (g34b_X 0).map hp_embed * g34b_X₀inv_found.map hp_embed = 1 := by
    rw [← Matrix.map_mul, g34b_X₀_mul_inv_found, Matrix.map_one _ (map_zero _) (map_one _)]
  have h0 : (g34b_X 0).map hp_embed = 0 := (smul_eq_zero.mp h).resolve_left hc
  rw [h0, zero_mul] at hX
  exact zero_ne_one hX

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The suppliers are necessary.** Any `ψ`, `e` meeting `hψ`, §2.3, §2.5 and §2.6 for a
function `limitPeriod` give `LimitPeriodSuppliers` for it: S2 with `g := ψ` (§2.3 forces
`ψ = limitPeriod − K` on `V ∩ germ`), S3 from the invertible `e u`, and S1 because at a point
where `limitPeriod` is not differentiable neither is `ψ`, and §2.6 at `j = 0` would then give
`Q_0 = 0`.
Source: `printedUntwist_range`, `range_prod_injective`, `printedQ_zero_ne`,
`fderiv_zero_of_not_differentiableAt`. -/
theorem suppliers_of_conjuncts (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (period : Base → Period) (germ : TopologicalSpace.Opens Base) (limitPeriod ψ : Base → Period)
    (e : Base → Period ≃ₗ[ℂ] Period)
    (hψ : AnalyticAt ℂ ψ 0)
    (hgraph : ∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u))
    (he : ∀ u ∈ V ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v)
    (hderiv : ∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1)) :
    LimitPeriodSuppliers slitPin curvePin appendixPin period germ limitPeriod := by
  have hψS : ∀ u ∈ V ∩ (germ : Set Base),
      ψ u = limitPeriod u - G34PlaneWitnessTop.ofMatL (shearMat u) := by
    intro u hu
    have h := hgraph u hu
    rw [printedUntwist_range] at h
    have h2 := range_prod_injective h
    apply G34PlaneWitnessTop.ofMatL.symm.injective
    rw [map_sub, LinearEquiv.symm_apply_apply, ← wtr_toMat_eq_symm, ← wtr_toMat_eq_symm]
    exact h2
  have hev : ∀ u ∈ V ∩ (germ : Set Base),
      ψ =ᶠ[𝓝 u] fun t ↦ limitPeriod t - G34PlaneWitnessTop.ofMatL (shearMat t) := fun u hu ↦
    Filter.eventually_of_mem ((isOpen_patch germ).mem_nhds hu) fun t ht ↦ hψS t ht
  refine ⟨fun u hu ↦ ?_, ⟨ψ, hψ, Filter.Eventually.of_forall fun u hu ↦ hψS u hu⟩,
    fun u hu ↦ ?_⟩
  · by_contra hnd
    have hpos := pos_of_mem_V hu.1
    have hψnd : ¬ DifferentiableAt ℂ ψ u := by
      intro hd
      apply hnd
      have hL : limitPeriod =ᶠ[𝓝 u] fun t ↦ ψ t + G34PlaneWitnessTop.ofMatL (shearMat t) :=
        (hev u hu).mono fun t ht ↦ by
          change limitPeriod t = ψ t + _
          rw [ht, sub_add_cancel]
      exact (hd.add (hasFDerivAt_ofMat_shear u hpos).differentiableAt).congr_of_eventuallyEq hL
    have h := hderiv u hu (hgraph u hu) 0
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hψnd,
      flattenGraph_Mblock] at h
    simp only [ContinuousLinearMap.zero_apply, smul_zero, add_zero] at h
    exact printedQ_zero_ne (G34PlaneWitnessTop.ofMatL.map_eq_zero_iff.mp h.symm)
  · ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [← he u hu v]
    exact (LinearEquiv.map_eq_zero_iff (e u)).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **(B) is equivalent to the suppliers, at Top's constants.** Under Top's model-side binders as
written, a joint witness of every amended conjunct exists (`AmendedTopBinders`) if and only if
every function meeting the §2.2 plane equation satisfies S1–S3 (`LimitPeriodSuppliers`). So S1–S3
are exactly what (B) adds to Top's model-side binders, and no further obstruction is hidden in
the conjuncts §2.3–2.7.
Source: `amended_completion_of_suppliers`, `suppliers_of_conjuncts`, `limitPeriod_eqOn`,
`limitPeriod_fderiv_eq`. -/
theorem amended_completion_iff_suppliers (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction mark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hCor47 : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb)) :
    (∃ (limitPeriod : Base → Period)
      (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders slitPin curvePin appendixPin winding seed mark
        period limitPeriod positiveMark principalPath germ chart ψ columns e) ↔
    (∀ limitPeriod : Base → Period,
      VhsPlaneEq slitPin curvePin appendixPin germ hscale limitPeriod →
        LimitPeriodSuppliers slitPin curvePin appendixPin period germ limitPeriod) := by
  constructor
  · rintro ⟨L₀, _, ψ, _, e, ⟨_, _, _, _, _, _, _, _, _, _, _, hψ, _, _, hvhs, hgraph, _, _, _, _,
      he, hderiv⟩⟩ L hL
    have hL₀ : VhsPlaneEq slitPin curvePin appendixPin germ hscale L₀ :=
      fun u hu hb ↦ hvhs u hu hb (hperiod_compat_marking u hu hb)
    obtain ⟨hS1, ⟨g, hg, hgL⟩, hS3⟩ :=
      suppliers_of_conjuncts slitPin curvePin appendixPin period germ L₀ ψ e hψ hgraph he hderiv
    have heq := limitPeriod_eqOn slitPin curvePin appendixPin germ hscale L L₀ hL hL₀
    refine ⟨fun u hu ↦ ?_, ⟨g, hg, hgL.mono fun u h hu ↦ by rw [h hu, heq hu]⟩,
      fun u hu ↦ ?_⟩
    · exact (hS1 u hu).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_patch germ).mem_nhds hu) heq)
    · rw [limitPeriod_fderiv_eq slitPin curvePin appendixPin germ hscale L L₀ hL hL₀ u hu]
      exact hS3 u hu
  · exact amended_completion_of_suppliers slitPin curvePin appendixPin winding hWinding hdual
      hperiod hframe_compat_scalarExtension seed mark hJ hpol period mapsTo filtration_eq
      positiveMark principalPath germ hgerm hCor47 han hscale hperiod_compat_marking

end Reduction

#print axioms mlog_eq_blockLog
#print axioms flattenGraph_Mblock
#print axioms printedUntwist_range
#print axioms range_prod_injective
#print axioms limitPeriod_unique
#print axioms limitPeriod_eqOn
#print axioms limitPeriod_fderiv_eq
#print axioms exists_equiv_comp_eq_of_ker_eq
#print axioms exists_chart_of_graph
#print axioms derivative_identity
#print axioms conjuncts_of_suppliers
#print axioms amended_completion_of_suppliers
#print axioms printedQ_zero_ne
#print axioms suppliers_of_conjuncts
#print axioms amended_completion_iff_suppliers
#print axioms selected_limit_rank_of_flat_action_copy
#print axioms selected_limit_rank_copy
#print axioms limitPullback_finrank
#print axioms xsum_mulVec_eq_zero
#print axioms sum_printedQ_det_ne
#print axioms inl_mem_range_sum_mlog
#print axioms sum_log_intertwines_copy
#print axioms limitPullback_eq_paperGraph
#print axioms columns_chart_outright
#print axioms mem_of_subspaceTendsto
#print axioms origin_of_continuous

end HodgeLean.Foundations.Program.G34Native.G34PlaneCompletionActual
