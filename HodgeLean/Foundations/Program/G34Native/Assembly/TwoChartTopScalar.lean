module

public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartTopFrame
public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartRigidity
public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartUntwist
public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartEigen

/-! # FM-0.3 at Top's binders: the frame chart is a scalar multiple of one rational model chart

The coordinate step and the Baire step at the binders of `g34_actual_theoremA_of_premises`, for the
full model plane (both eigenblocks; no choice of the eigenblock that `LeftEig` pulls back to, and no
use of `hJ`):

* `periodToMat`: `wtr_toMat 4` as a linear equivalence `Period ≃ Mat₄(ℂ)`.
* `eigenCoords`: coordinates `((p, q), (r, s))` in the `weil_chart_eigenBasis` of the retained
  model (`-1` eigenvectors over `inl`, `inr`; `+1` eigenvectors over `inl`, `inr`), and
  `eigenCoords_mem`: every vector of `weil_period_F (period)` satisfies `q = Z p`, `r = Zᵀ s`.
* `top_phi_binders_scalar_member`: from the frame binders (`hframe_compat_scalarExtension` and
  the monodromy binders behind it, `hperiod_compat_marking`, `hperiod_compat_vhs`), the model
  binder `filtration_eq`, `han`, and the rank output of `g34_retained_periodMap_rank`, there is
  ONE rational isomorphism `ρ : H¹(seed, ℚ) ≃ (L).fiber ref` and a scalar `μ` with
  `eigenCoords (Ψ_ρ⁻¹ (L (chart⁻¹ (x, y)))) = ((μ x, μ y), (0, 0))` for all `x, y`,
  `Ψ_ρ = ρ_ℂ ∘ homologyEquiv`. So any joint witness must have a left embedding that is `μ` times
  the rational model chart of the `-1` eigenspace. What remains for `False` is FM-0.2 at Top's
  types (the frame block `L(Block₁)` is isotropic, the model `inl` block is not). -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

open MarkedReferencePrymEndpoint (boundaryAnchor index marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

local notation "Base" => (Fin 17 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "W" => retainedSmoothingW
local notation "V" => (marked_smoothing_domain W : Set Base)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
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
local notation "Block" => (Fin 4 → ℂ)


namespace G34TwoChartTop

open G34TwoChart

local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "nrm" => weil_period_normalization 3 1

/-- `wtr_toMat 4` as a linear equivalence.
Source: `wtr_toMat` (`finProdFinEquiv`). -/
def periodToMat : Period ≃ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun := wtr_toMat 4
  invFun M := fun k ↦ M (finProdFinEquiv.symm (Fin.cast (sq 4) k)).1
    (finProdFinEquiv.symm (Fin.cast (sq 4) k)).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    funext k
    simp [wtr_toMat]
  right_inv M := by
    ext i j
    simp [wtr_toMat]

theorem periodToMat_apply (z : Period) : periodToMat z = wtr_toMat 4 z := rfl

/-- The eigen basis of the retained model.
Source: `weil_chart_eigenBasis`, `weil_period_normalization_ne`. -/
abbrev eigenB : Module.Basis (Fin 2 × (Fin 4 ⊕ Fin 4)) ℂ (ℂ ⊗[ℤ] Λ) :=
  weil_chart_eigenBasis nrm (weil_period_normalization_ne 3 1 (by norm_num))

/-- Coordinates `((p, q), (r, s))` in the eigen basis: `p, q` the `-1` coordinates over
`inl, inr`, and `r, s` the `+1` coordinates over `inl, inr`.
Source: `weil_chart_eigenBasis`. -/
def eigenCoords : (ℂ ⊗[ℤ] Λ) →ₗ[ℂ] ((Block × Block) × (Block × Block)) :=
  ((LinearMap.pi fun i ↦ eigenB.coord (0, Sum.inl i)).prod
      (LinearMap.pi fun i ↦ eigenB.coord (0, Sum.inr i))).prod
    ((LinearMap.pi fun i ↦ eigenB.coord (1, Sum.inl i)).prod
      (LinearMap.pi fun i ↦ eigenB.coord (1, Sum.inr i)))

set_option maxHeartbeats 400000 in
/-- The eigen coordinates of a model frame vector.
Source: `weil_chart_eigenBasis_apply`, `weil_period_frame`. -/
theorem eigenB_repr_frame (Z : Matrix (Fin 4) (Fin 4) ℂ) (k : Fin (3 + 1) ⊕ Fin (3 + 1))
    (p : Fin 2 × (Fin 4 ⊕ Fin 4)) :
    eigenB.repr (weil_period_frame nrm Z k) p =
      Sum.elim (fun i ↦ if p.1 = 0 then Sum.elim (fun l ↦ if l = i then 1 else 0)
          (fun j ↦ Z j i) p.2 else 0)
        (fun i ↦ if p.1 = 1 then Sum.elim (fun j ↦ Z i j) (fun l ↦ if l = i then 1 else 0) p.2
          else 0) k := by
  have h0 : ∀ q, weil_period_eigen nrm (-1) q = eigenB (0, q) := fun q ↦ by
    rw [weil_chart_eigenBasis_apply]; simp
  have h1 : ∀ q, weil_period_eigen nrm 1 q = eigenB (1, q) := fun q ↦ by
    rw [weil_chart_eigenBasis_apply]; simp
  rcases p with ⟨a, q⟩
  cases k with
  | inl i =>
    simp only [weil_period_frame, Sum.elim_inl, h0, map_add, map_sum, map_smul,
      Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul]
    fin_cases a <;> rcases q with l | l <;> simp [eq_comm, Finsupp.single_apply]
  | inr i =>
    simp only [weil_period_frame, Sum.elim_inr, h1, map_add, map_sum, map_smul,
      Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul]
    fin_cases a <;> rcases q with l | l <;> simp [eq_comm, Finsupp.single_apply]

set_option maxHeartbeats 400000 in
/-- **The model plane in eigen coordinates.** Every vector of `weil_period_F nrm Z` has
coordinates with `q = Z p` and `r = Zᵀ s` (`G34TwoChart.modelPlaneRel`).
Source: `eigenB_repr_frame`; `Submodule.span_le`. -/
theorem eigenCoords_mem (Z : Matrix (Fin 4) (Fin 4) ℂ) {v : ℂ ⊗[ℤ] Λ}
    (hv : v ∈ weil_period_F nrm Z) : modelPlaneRel Z (eigenCoords v) := by
  let S : Submodule ℂ (ℂ ⊗[ℤ] Λ) :=
    { carrier := {w | modelPlaneRel Z (eigenCoords w)}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, modelPlaneRel, map_add, Prod.fst_add, Prod.snd_add,
          Matrix.mulVec_add] at ha hb ⊢
        exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
      zero_mem' := by simp [modelPlaneRel]
      smul_mem' := by
        intro k a ha
        simp only [Set.mem_setOf_eq, modelPlaneRel, map_smul, Prod.smul_fst, Prod.smul_snd,
          Matrix.mulVec_smul] at ha ⊢
        exact ⟨by rw [ha.1], by rw [ha.2]⟩ }
  have hspan : weil_period_F nrm Z ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    show modelPlaneRel Z (eigenCoords (weil_period_frame nrm Z k))
    have hk := eigenB_repr_frame Z k
    refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
    · simp only [eigenCoords, LinearMap.prod_apply, Function.prod, LinearMap.pi_apply,
        Module.Basis.coord_apply]
      simp_rw [hk]
      cases k <;> simp [Matrix.mulVec, dotProduct, hk]
    · simp only [eigenCoords, LinearMap.prod_apply, Function.prod, LinearMap.pi_apply,
        Module.Basis.coord_apply]
      simp_rw [hk]
      cases k <;> simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hk]
  exact hspan hv

set_option maxHeartbeats 400000 in
/-- The eigen coordinates determine the vector.
Source: `Module.Basis.repr` is injective. -/
theorem eigenCoords_eq_zero {v : ℂ ⊗[ℤ] Λ} (h : eigenCoords v = 0) : v = 0 := by
  refine eigenB.repr.injective ?_
  ext ⟨a, q⟩
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  fin_cases a <;> rcases q with i | i
  · exact congrFun (congrArg (fun z ↦ z.1.1) h) i
  · exact congrFun (congrArg (fun z ↦ z.1.2) h) i
  · exact congrFun (congrArg (fun z ↦ z.2.1) h) i
  · exact congrFun (congrArg (fun z ↦ z.2.2) h) i

set_option maxHeartbeats 400000 in
/-- A linear map on `Block × Block` in block-matrix form.
Source: `LinearMap.toMatrix'_mulVec`. -/
theorem block_split_apply (f : Block × Block →ₗ[ℂ] Block) (x y : Block) :
    f (x, y) = LinearMap.toMatrix' (f ∘ₗ LinearMap.inl ℂ Block Block) *ᵥ x +
      LinearMap.toMatrix' (f ∘ₗ LinearMap.inr ℂ Block Block) *ᵥ y := by
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
    LinearMap.comp_apply, ← map_add, LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk,
    add_zero, zero_add]

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **FM-0.3 at Top's binders: one rational model chart, up to a scalar.** Under the frame
binders, the model binder `filtration_eq`, the vhs binder (with its marking antecedent
`hperiod_compat_marking`), `han` and the full rank of `d period` at one point `t₀` of
`SlitPatch ∩ germ` (the output of `g34_retained_periodMap_rank`), there are ONE rational
isomorphism `ρ : H¹(seed, ℚ) ≃ (L).fiber ref` and ONE scalar `μ` such that, with
`Ψ_ρ = ρ_ℂ ∘ homologyEquiv`, the eigen coordinates of `Ψ_ρ⁻¹ (leftEmbed (chart⁻¹ (x, y)))` are
`((μ x, μ y), (0, 0))` for all `x, y`. The binders are quoted from
`g34_actual_theoremA_of_premises`.
Source: `top_frame_le_model`, `eigenCoords_mem`, `G34TwoChart.two_chart_full_plane_scalar`,
`G34TwoChartUntwist.countable_linearEquiv`. -/
theorem top_phi_binders_scalar_member
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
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
    (period : Base → Period) (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base)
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
    (hperiod_compat_vhs : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb)) →
      (LinearMap.range (G34RetainedPeriodPin.frame period 1 c u).toLinearMap).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ E)
    (t₀ : Base) (ht₀ : t₀ ∈ V ∩ (germ : Set Base))
    (hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ period t₀ : Base →ₗ[ℂ] Period)) =
      Module.finrank ℂ Period) :
    ∃ ρ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref, ∃ μ : ℂ, μ ≠ 0 ∧
      ∀ x y : Block, eigenCoords
        (((weil_period_homologyEquiv 3 1 (by norm_num) seed).trans
          (LinearEquiv.baseChange ℚ ℂ _ _ ρ)).symm
          (appendixPin.leftEmbed ((marked_root_limit_chart true).symm (x, y)))) =
        ((μ • x, μ • y), (0, 0)) := by
  classical
  have hmodel : ∀ u ∈ V ∩ (germ : Set Base), ∃ ρ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ]
      (D).variation.L.fiber ref,
      (Matrix.toLin' (wtr_toMat 4 (period u))).graph.map
          (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) ≤
        (weil_period_F nrm (wtr_toMat 4 (period u))).map
          (ρ.toLinearMap.baseChange ℂ ∘ₗ
            (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) := fun u hu ↦ by
    have hbre : ∀ j, 0 < ((⟨_, hscale u hu⟩ : boundary_punctured 17).val j).re :=
      fun j ↦ slit_scaled_re_pos slitPin hu.1 j
    exact top_frame_le_model slitPin curvePin appendixPin winding hWinding hdual hperiod
      hframe_compat_scalarExtension seed mark period filtration_eq u hu.1 (hscale u hu)
      (hperiod_compat_vhs u hu hbre (hperiod_compat_marking u hu hbre))
  obtain ⟨ρ₀, -⟩ := hmodel t₀ ht₀
  haveI : Module.Finite ℚ (HQ (retainedSeedFibre seed).X 1) := Module.Finite.equiv ρ₀.symm
  haveI := G34TwoChartUntwist.countable_linearEquiv (HQ (retainedSeedFibre seed).X 1)
    ((D).variation.L.fiber ref)
  let Ψ : (HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref) →
      (ℂ ⊗[ℤ] Λ ≃ₗ[ℂ] ℂ ⊗[ℚ] (D).variation.L.fiber ref) := fun ρ ↦
    (weil_period_homologyEquiv 3 1 (by norm_num) seed).trans (LinearEquiv.baseChange ℚ ℂ _ _ ρ)
  let G : (HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref) →
      (Block × Block →ₗ[ℂ] (Block × Block) × (Block × Block)) := fun ρ ↦
    eigenCoords ∘ₗ (Ψ ρ).symm.toLinearMap ∘ₗ appendixPin.leftEmbed ∘ₗ
      (marked_root_limit_chart true).symm.toLinearMap
  let p₁ : (Block × Block) × (Block × Block) →ₗ[ℂ] Block :=
    LinearMap.fst ℂ Block Block ∘ₗ LinearMap.fst ℂ (Block × Block) (Block × Block)
  let p₂ : (Block × Block) × (Block × Block) →ₗ[ℂ] Block :=
    LinearMap.snd ℂ Block Block ∘ₗ LinearMap.fst ℂ (Block × Block) (Block × Block)
  let p₃ : (Block × Block) × (Block × Block) →ₗ[ℂ] Block :=
    LinearMap.fst ℂ Block Block ∘ₗ LinearMap.snd ℂ (Block × Block) (Block × Block)
  let p₄ : (Block × Block) × (Block × Block) →ₗ[ℂ] Block :=
    LinearMap.snd ℂ Block Block ∘ₗ LinearMap.snd ℂ (Block × Block) (Block × Block)
  let A : (Block × Block →ₗ[ℂ] Block) → Matrix (Fin 4) (Fin 4) ℂ := fun f ↦
    LinearMap.toMatrix' (f ∘ₗ LinearMap.inl ℂ Block Block)
  let B : (Block × Block →ₗ[ℂ] Block) → Matrix (Fin 4) (Fin 4) ℂ := fun f ↦
    LinearMap.toMatrix' (f ∘ₗ LinearMap.inr ℂ Block Block)
  have hG : ∀ ρ x y, G ρ (x, y) =
      ((A (p₁ ∘ₗ G ρ) *ᵥ x + B (p₁ ∘ₗ G ρ) *ᵥ y, A (p₂ ∘ₗ G ρ) *ᵥ x + B (p₂ ∘ₗ G ρ) *ᵥ y),
        (A (p₃ ∘ₗ G ρ) *ᵥ x + B (p₃ ∘ₗ G ρ) *ᵥ y, A (p₄ ∘ₗ G ρ) *ᵥ x + B (p₄ ∘ₗ G ρ) *ᵥ y)) := by
    intro ρ x y
    rw [← block_split_apply, ← block_split_apply, ← block_split_apply, ← block_split_apply]
    rfl
  have hrel : ∀ t ∈ V ∩ (germ : Set Base), ∃ ρ, ∀ x : Block,
      modelPlaneRel (periodToMat (period t))
        ((A (p₁ ∘ₗ G ρ) *ᵥ x + B (p₁ ∘ₗ G ρ) *ᵥ (periodToMat (period t) *ᵥ x),
          A (p₂ ∘ₗ G ρ) *ᵥ x + B (p₂ ∘ₗ G ρ) *ᵥ (periodToMat (period t) *ᵥ x)),
        (A (p₃ ∘ₗ G ρ) *ᵥ x + B (p₃ ∘ₗ G ρ) *ᵥ (periodToMat (period t) *ᵥ x),
          A (p₄ ∘ₗ G ρ) *ᵥ x + B (p₄ ∘ₗ G ρ) *ᵥ (periodToMat (period t) *ᵥ x))) := by
    intro t ht
    obtain ⟨ρ, hρ⟩ := hmodel t ht
    refine ⟨ρ, fun x ↦ ?_⟩
    rw [← hG]
    have hx : (x, wtr_toMat 4 (period t) *ᵥ x) ∈ (Matrix.toLin' (wtr_toMat 4 (period t))).graph := by
      rw [LinearMap.mem_graph_iff, Matrix.toLin'_apply]
    obtain ⟨w, hw, hwe⟩ := hρ (Submodule.mem_map_of_mem hx)
    have hw' : (Ψ ρ).symm (appendixPin.leftEmbed ((marked_root_limit_chart true).symm
        (x, wtr_toMat 4 (period t) *ᵥ x))) = w := by
      exact (LinearEquiv.symm_apply_eq (Ψ ρ)).2 hwe.symm
    change modelPlaneRel (wtr_toMat 4 (period t)) (eigenCoords ((Ψ ρ).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm
        (x, wtr_toMat 4 (period t) *ᵥ x)))))
    rw [hw']
    exact eigenCoords_mem _ hw
  obtain ⟨ρ, hb₁, ha₂, ha₃, hb₃, ha₄, hb₄, μ, ha₁, hb₂⟩ :=
    two_chart_full_plane_scalar (by norm_num) periodToMat
      (fun ρ ↦ A (p₁ ∘ₗ G ρ)) (fun ρ ↦ B (p₁ ∘ₗ G ρ)) (fun ρ ↦ A (p₂ ∘ₗ G ρ))
      (fun ρ ↦ B (p₂ ∘ₗ G ρ)) (fun ρ ↦ A (p₃ ∘ₗ G ρ)) (fun ρ ↦ B (p₃ ∘ₗ G ρ))
      (fun ρ ↦ A (p₄ ∘ₗ G ρ)) (fun ρ ↦ B (p₄ ∘ₗ G ρ))
      period _ (slitPatch_germ_isOpen germ) han t₀ ht₀ hrank hrel
  have hfin : ∀ x y : Block, eigenCoords ((Ψ ρ).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm (x, y)))) =
      ((μ • x, μ • y), (0, 0)) := by
    intro x y
    change G ρ (x, y) = _
    rw [hG]
    rw [hb₁, ha₂, ha₃, hb₃, ha₄, hb₄, ha₁, hb₂]
    simp [Matrix.smul_mulVec]
  refine ⟨ρ, μ, ?_, hfin⟩
  rintro rfl
  have hinj : Function.Injective appendixPin.leftEmbed := fun a b hab ↦
    appendixPin.leftMark.injective (Subtype.ext hab)
  have hv : ∀ x y : Block,
      appendixPin.leftEmbed ((marked_root_limit_chart true).symm (x, y)) = 0 := by
    intro x y
    have h0 := hfin x y
    simp only [zero_smul] at h0
    have h1 := eigenCoords_eq_zero h0
    exact ((LinearEquiv.symm_apply_eq (Ψ ρ)).1 h1).trans (map_zero _)
  have h1 := hinj ((hv (Pi.single 0 1) 0).trans (map_zero _).symm)
  have h2 := congrArg (marked_root_limit_chart true) h1
  rw [LinearEquiv.apply_symm_apply, map_zero, Prod.mk_eq_zero] at h2
  have h3 := congrFun h2.1 0
  simp at h3

#print axioms periodToMat
#print axioms eigenCoords_mem
#print axioms eigenCoords_eq_zero
#print axioms top_phi_binders_scalar_member

end G34TwoChartTop

end HodgeLean.Foundations.Program.G34Native
