module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PeriodMap
public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartLogIntertwine
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualMonodromy
public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartHermitian
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodNormalization

/-! # FM-0.3 at Top's binders: the frame side (steps I1, I2 frame half, I5) and the model Gram

Instantiation of the FM-0 chart-free core at the binders of `g34_actual_theoremA_of_premises`
(`Assembly.Top`), as far as the frame chart goes. Notation as in `Assembly.PeriodMap`.

* `retained_model_eigen_gram`: in the `weil_period_eigen` basis with `s = -1`, the Hermitian Gram
  `i E(v_i, conj v_j)` of the retained model is `(2/√3) · diag(1⁴, (-1)⁴)`; on the `inl` block it is
  `(2/√3) • 1`.
* `slit_radius_eq_one`, `slit_scaled_re_pos`, `slitPatch_germ_isOpen` (I5): the slit radius is
  `markedRootPlumbingRadius = 1`, the condition `hb` of `hperiod_compat_vhs` holds at every point
  of `SlitPatch`, and `SlitPatch ∩ germ` is open.
* `top_untwist_intertwine` (I1 at Top's types): from the rank lemma's monodromy binders,
  `expNil(Σ_j ℓ_j (log T_j)_ℂ) ∘ L = L ∘ marked_limit_untwist`, `ℓ_j = log(u_j)/(2πi)`.
* `top_principalLift_coord` : the untwist coordinates of `boundary_untwisted` at `u / r` are the
  printed `ℓ_j` (`r = 1`), so the two untwists cancel with constant `K₀ = 1`.
* `top_frame_graph_le_lifted` (I2, frame half): `hperiod_compat_vhs` (with
  `hperiod_compat_marking`) gives `L chart⁻¹ (graph (period u)) ≤ boundary_lifted … (u / r)`: the
  graph of `period u` over the first block, carried by the fixed map `L ∘ chart⁻¹`, lies in the
  transported Hodge plane `F¹` of the fibre at `u`, with no `u`-dependent twist left. -/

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

/-! ### The model Gram (`inl` case) -/

set_option maxHeartbeats 400000 in
/-- **The retained model's Hermitian Gram in the `weil_period_eigen` basis.** For the retained model
(`m = 3`, `q = 1`, form `weil_period_E (weil_period_diag 3 1)`, normalization
`weil_period_normalization 3 1`) and the eigenvalue `s = -1` (the block of `weil_period_frame` that
is the graph of `Z` over `inl`), `i E(v_i, conj v_j) = (2/√3) · δ_ij · (±1)`, with `+1` on `inl` and
`-1` on `inr`. Source: van Geemen, LNM 1594, §§5.7–5.10 (citation not checked against the text);
`weil_chart_eigen_hermitian_gram`, `weil_period_normalization_sign`. -/
theorem retained_model_eigen_gram (i j : Fin 4 ⊕ Fin 4) :
    Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ
        (weil_period_eigen (weil_period_normalization 3 1) (-1) i)
        (b2_conj (weil_period_Lattice (Fin 4 ⊕ Fin 4))
          (weil_period_eigen (weil_period_normalization 3 1) (-1) j)) =
      if i = j then (2 / (Real.sqrt 3 : ℂ)) * Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ -1) i
      else 0 := by
  rw [weil_chart_eigen_hermitian_gram (n := 4) (weil_period_diag 3 1)
    (weil_period_normalization 3 1) (weil_period_normalization_sign 3 1 (by norm_num)) (-1)
    (Or.inr rfl) i j]
  simp

set_option maxHeartbeats 400000 in
/-- **The `inl` base block of the model Gram is `(2/√3) • 1`.** This is the scaled-isometry input
of `G34TwoChart.no_scaled_isometry_isotropic_block` in the `inl` case, with `κ = 2/√3 ≠ 0`.
Source: `retained_model_eigen_gram`. -/
theorem retained_model_eigen_gram_inl :
    (Matrix.of fun i j : Fin 4 ↦ Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ
        (weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inl i))
        (b2_conj (weil_period_Lattice (Fin 4 ⊕ Fin 4))
          (weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inl j)))) =
      (2 / (Real.sqrt 3 : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      (2 / (Real.sqrt 3 : ℂ)) ≠ 0 := by
  refine ⟨?_, div_ne_zero two_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne')⟩
  ext i j
  rw [Matrix.of_apply, retained_model_eigen_gram]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply_ne h]

/-! ### I5: the slit, its radius, and openness -/

variable (slitPin : G34SlitComparisonPin)

/-- The slit radius is `markedRootPlumbingRadius = 1`.
Source: `G34SlitComparisonPin.radius_eq`; `markedRootPlumbingRadius`. -/
theorem slit_radius_eq_one : ((D).radius : ℂ) = 1 := by
  rw [hr]
  simp [markedRootPlumbingRadius]

/-- **I5 (condition `hb`).** At every point of `SlitPatch`, the rescaled point `u / r` has positive
real parts; so the antecedent `hb` of `hperiod_compat_marking` and `hperiod_compat_vhs` holds on
all of `SlitPatch ∩ germ`.
Source: `boundary_positiveSlit`; `MarkedDiagonalIntegralDataOf.radius_pos`. -/
theorem slit_scaled_re_pos {u : Base} (hu : u ∈ V) (j : Fin 17) :
    0 < (u j / ((D).radius : ℂ)).re := by
  rw [Complex.div_ofReal_re]
  exact div_pos (hu.2 j) (D).radius_pos

/-- **I5 (openness).** `SlitPatch ∩ germ` is open.
Source: `marked_smoothing_domain`, `TopologicalSpace.Opens`. -/
theorem slitPatch_germ_isOpen (germ : TopologicalSpace.Opens Base) :
    IsOpen (V ∩ (germ : Set Base)) :=
  (marked_smoothing_domain W).isOpen.inter germ.isOpen

set_option maxHeartbeats 400000 in
/-- **The untwist coordinates agree.** The `j`-th coordinate of the principal lift of `u / r`,
used by `boundary_untwisted`, is the printed `log(u_j) / (2πi)` of `marked_limit_untwist`
(`r = 1`). So the two untwists cancel with constant `K₀ = 1`.
Source: `boundary_principalLift`, `Function.Periodic.invQParam`; `slit_radius_eq_one`. -/
theorem top_principalLift_coord (u : Base)
    (hb : (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17) (j : Fin 17) :
    ((boundary_principalLift ⟨_, hb⟩ j : ℍ) : ℂ) =
      Complex.log (u j) / (2 * Real.pi * Complex.I) := by
  change Function.Periodic.invQParam 1 (u j / ((D).radius : ℂ)) = _
  rw [slit_radius_eq_one slitPin, div_one, Function.Periodic.invQParam]
  push_cast
  ring

/-! ### I1 at Top's types -/

variable (curvePin : G34CurvePeriodMarkPin slitPin)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **I1 at Top's binders.** From the monodromy binders of the rank lemma
(`hframe_compat_scalarExtension` with its antecedent supplied by
`g34_phi_reference_rational_return`), on the left embedding `L`:
`expNil(Σ_j ℓ_j (log T_j)_ℂ) (L x) = L (marked_limit_untwist 1 c u x)`, `ℓ_j = log(u_j)/(2πi)`.
Source: `g34_retained_signed_actual_log`, `G34TwoChart.expNil_apply_of_intertwine`; (H1)
`g34b_h1_aux`. -/
theorem top_untwist_intertwine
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
    (ℓ : Fin 17 → ℂ) (x : Ambient) :
    e1_expNil (∑ j, ℓ j • (e1_monodromyLog (T(j))).baseChange ℂ) (appendixPin.leftEmbed x) =
      appendixPin.leftEmbed
        (((LinearMap.id - Matrix.toLin' (∑ j, ℓ j • M(j))) : Module.End ℂ Ambient) x) := by
  have hlog : ∀ j y, (e1_monodromyLog (T(j))).baseChange ℂ (appendixPin.leftEmbed y) =
      -appendixPin.leftEmbed (Matrix.toLin' M(j) y) := fun j y ↦
    LinearMap.congr_fun (g34_retained_signed_actual_log slitPin curvePin appendixPin winding
      hWinding hdual hperiod hframe_compat_scalarExtension j).2 y
  have hMM : ∀ j k, M(j) * M(k) = 0 := by
    intro j k
    simp only [g34b_Mlog, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.map_mul, g34b_h1_aux j k, Matrix.map_zero _ (map_zero _), smul_zero, smul_zero]
  have hSS : (∑ j, ℓ j • M(j)) * (∑ j, ℓ j • M(j)) = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [smul_mul_smul_comm, hMM, smul_zero]
  have hsum : ∑ j, ℓ j • Matrix.toLin' M(j) = Matrix.toLin' (∑ j, ℓ j • M(j)) := by
    rw [map_sum]
    simp only [map_smul]
  have hB : (-(∑ j, ℓ j • Matrix.toLin' M(j))) * (-(∑ j, ℓ j • Matrix.toLin' M(j))) = 0 := by
    rw [hsum, neg_mul_neg, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hSS, map_zero]
  have hN := G34TwoChart.sum_smul_apply_of_intertwine appendixPin.leftEmbed
    (fun j ↦ e1_monodromyLog (T(j))) (fun j ↦ Matrix.toLin' M(j)) ℓ hlog
  have hinj : Function.Injective appendixPin.leftEmbed := by
    intro a b hab
    exact appendixPin.leftMark.injective (Subtype.ext hab)
  have hdim : 2 ≤ Module.finrank ℂ (ℂ ⊗[ℚ] (D).variation.L.fiber ref) := by
    have h8 : Module.finrank ℂ Ambient ≤
        Module.finrank ℂ (ℂ ⊗[ℚ] (D).variation.L.fiber ref) :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (appendixPin.leftEmbed : Ambient →ₗ[ℂ] ℂ ⊗[ℚ] (D).variation.L.fiber ref)) hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h8
    omega
  refine (G34TwoChart.expNil_apply_of_intertwine appendixPin.leftEmbed _ _ hB hN hdim x).trans ?_
  rw [hsum]
  congr 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The truncated exponential in `boundary_untwisted` is injective (the logarithms are commuting
nilpotents, since every `T_j` has `(T_j - 1)² = 0` and the coordinate monodromies commute).
Source: `g34_retained_signed_actual_log`, `boundary_actual_log_commute`,
`G34TwoChart.isUnit_expNil_sum_baseChange`. -/
theorem top_untwist_injective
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
    (z : Fin 17 → ℂ) :
    Function.Injective (e1_expNil (∑ j, z j • (e1_monodromyLog (T(j))).baseChange ℂ)) := by
  have hu : ∀ k, IsNilpotent (T(k) - 1) := fun k ↦
    ⟨2, (g34_retained_signed_actual_log slitPin curvePin appendixPin winding
      hWinding hdual hperiod hframe_compat_scalarExtension k).1⟩
  have hunit := G34TwoChart.isUnit_expNil_sum_baseChange (fun j ↦ e1_monodromyLog (T(j)))
    (fun j ↦ e1_monodromyLog_isNilpotent _)
    (boundary_actual_log_commute (D).variation (fun _ ↦ (D).reference) hu) z
  exact (Module.End.isUnit_iff _).1 hunit |>.1

/-! ### I2, frame half -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The range of the untwisted frame is the printed untwist of the graph of `period u`.
Source: `G34RetainedPeriodPin.frame`, `boundary_graphInclusion`, `LinearMap.graph_eq_range_prod`. -/
theorem frame_range_eq (period : Base → Period) (u : Base) :
    LinearMap.range (G34RetainedPeriodPin.frame period 1 c u).toLinearMap =
      (Matrix.toLin' (wtr_toMat 4 (period u))).graph.map
        (MarkedFullSlitMarking.printedUntwist 1 c u) := by
  rw [LinearMap.graph_eq_range_prod, ← LinearMap.range_comp]
  rfl

/-- The left chart is the plain coordinate split.
Source: `marked_root_limit_chart`. -/
theorem marked_root_limit_chart_true :
    marked_root_limit_chart true = LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **I1 in the frame chart.** `L ∘ chart⁻¹ ∘ printedUntwist u = expNil(Σ ℓ_j N_j) ∘ L ∘ chart⁻¹`.
Source: `top_untwist_intertwine`, `MarkedFullSlitMarking.printedUntwist`,
`marked_limit_untwist`. -/
theorem top_frame_comp_eq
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
    (u : Base) (hb : (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (y : Block × Block) :
    appendixPin.leftEmbed ((marked_root_limit_chart true).symm
        (MarkedFullSlitMarking.printedUntwist 1 c u y)) =
      e1_expNil (∑ j, ((boundary_principalLift ⟨_, hb⟩ j : ℍ) : ℂ) •
        (e1_monodromyLog (T(j))).baseChange ℂ)
        (appendixPin.leftEmbed ((marked_root_limit_chart true).symm y)) := by
  refine (congrArg appendixPin.leftEmbed ?_).trans (top_untwist_intertwine slitPin curvePin
    appendixPin winding hWinding hdual hperiod hframe_compat_scalarExtension
    (fun j ↦ ((boundary_principalLift ⟨_, hb⟩ j : ℍ) : ℂ)) _).symm
  have hS : (∑ j, (Complex.log (u j) / (2 * Real.pi * Complex.I)) • M(j)) =
      ∑ j, ((boundary_principalLift ⟨_, hb⟩ j : ℍ) : ℂ) • M(j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [top_principalLift_coord slitPin u hb j]
  rw [MarkedFullSlitMarking.printedUntwist, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, marked_limit_untwist, hS,
    marked_root_limit_chart_true]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **I2, frame half, at Top's binders.** If `hperiod_compat_vhs` holds at `u` (its antecedent
`hperiod_compat_marking` and the condition `hb` supplied), then the graph of `period u` over the
first block, carried by the fixed map `L ∘ chart⁻¹`, lies in the transported Hodge plane
`boundary_lifted … (u / r) 1` (the plane `F¹` of the fibre at `u / r`, transported to the
reference fibre). No `u`-dependent untwist is left (`K₀ = 1`).
Source: `top_untwist_intertwine`, `top_principalLift_coord`, `top_untwist_injective`,
`frame_range_eq`. -/
theorem top_frame_graph_le_lifted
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
    (period : Base → Period) (u : Base)
    (hb : (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hvhs : (LinearMap.range (G34RetainedPeriodPin.frame period 1 c u).toLinearMap).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E) :
    (Matrix.toLin' (wtr_toMat 4 (period u))).graph.map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) ≤
      boundary_lifted (D).variation (fun _ ↦ (D).reference) (boundary_principalLift ⟨_, hb⟩) 1 := by
  have hinjX := top_untwist_injective slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension (fun j ↦ ((boundary_principalLift ⟨_, hb⟩ j : ℍ) : ℂ))
  intro v hv
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hv
  have hmem : appendixPin.leftEmbed ((marked_root_limit_chart true).symm
      (MarkedFullSlitMarking.printedUntwist 1 c u g)) ∈
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E := by
    rw [← hvhs, frame_range_eq]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hg)
  have h2 := hmem.1
  rw [top_frame_comp_eq slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension u hb g] at h2
  obtain ⟨w, hw, hwX⟩ := Submodule.mem_map.1 h2
  have hw' : (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) g = w :=
    (hinjX hwX).symm
  rw [hw']
  exact hw

/-! ### I3, model side, and step (a) at Top's binders -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **I3 at Top's binders (one fibre).** At a rescaled point `b` with positive real parts, and for
any rational identification `τ` of a fibre `b' = b` with the reference fibre, the transported
Hodge plane `τ_ℂ (F¹_{b'})` is the image of the model plane `weil_period_F (period (r b))` under
`ρ_ℂ ∘ homologyEquiv`, for the rational isomorphism `ρ = τ ∘ compare_b⁻¹ ∘ mark_{r b}` of the
seed's `H¹` with the reference fibre.
Source: `RespectsFiltration` (`filtration_eq`), `MarkedDiagonalIntegralDataOf.compare_filtration`. -/
theorem top_transported_eq_model
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (period : Base → Period) (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (b' : boundary_punctured 17) (hbb : b' = b)
    (τ : (D).variation.L.fiber b' ≃ₗ[ℚ] (D).variation.L.fiber ref) :
    ∃ ρ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref,
      ((D).variation.F 1 b').map (τ.toLinearMap.baseChange ℂ) =
        (weil_period_F (weil_period_normalization 3 1)
            (wtr_toMat 4 (period (fun j ↦ ((D).radius : ℂ) * b.val j)))).map
          (ρ.toLinearMap.baseChange ℂ ∘ₗ
            (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) := by
  subst hbb
  let tb : marked_smoothing_domain W := ⟨fun j ↦ ((D).radius : ℂ) * b'.val j, (D).chart_mem b' hb⟩
  let C := (D).compare b' hb
  refine ⟨(mark tb).trans (C.symm.trans τ), ?_⟩
  have hF := (D).compare_filtration b' hb
  have hM := filtration_eq tb
  have hCC : (C.symm.toLinearMap.baseChange ℂ) ∘ₗ (C.toLinearMap.baseChange ℂ) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, LinearEquiv.symm_comp, LinearMap.baseChange_id]
  have hFb : (D).variation.F 1 b' =
      (((D).variation.F 1 b').map (C.toLinearMap.baseChange ℂ)).map
        (C.symm.toLinearMap.baseChange ℂ) := by
    rw [← Submodule.map_comp, hCC, Submodule.map_id]
  rw [hFb, hF]
  change ((b60c_F (retainedPrymFibre tb)).map (C.symm.toLinearMap.baseChange ℂ)).map
      (τ.toLinearMap.baseChange ℂ) = _
  rw [← hM]
  refine (Submodule.map_comp _ _ _).symm.trans ?_
  refine (Submodule.map_comp _ _ _).symm.trans ?_
  have hbc : ((mark tb).trans (C.symm.trans τ)).toLinearMap.baseChange ℂ =
      τ.toLinearMap.baseChange ℂ ∘ₗ
        (C.symm.toLinearMap.baseChange ℂ ∘ₗ (mark tb).toLinearMap.baseChange ℂ) := by
    show (τ.toLinearMap ∘ₗ (C.symm.toLinearMap ∘ₗ (mark tb).toLinearMap)).baseChange ℂ = _
    rw [LinearMap.baseChange_comp]
    exact congrArg (τ.toLinearMap.baseChange ℂ ∘ₗ ·) (LinearMap.baseChange_comp _ _)
  congr 1
  refine Eq.trans ?_ (congrArg (fun f ↦ f ∘ₗ
    (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) hbc).symm
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Step (a) of FM-0.3 at Top's binders.** For every `u ∈ SlitPatch ∩ germ`, the graph of
`period u` over the first block, carried by the fixed map `L ∘ chart⁻¹`, lies in the image of the
model plane `weil_period_F (period u)` under `ρ_ℂ ∘ homologyEquiv` for some rational isomorphism
`ρ : H¹(seed, ℚ) ≃ (L).fiber ref`. The `ρ` range over a countable type
(`G34TwoChartUntwist.countable_linearEquiv`), and `L ∘ chart⁻¹` does not depend on `u`.
Source: `top_frame_graph_le_lifted`, `top_transported_eq_model`, `slit_radius_eq_one`. -/
theorem top_frame_le_model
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
    (u : Base) (hu : u ∈ V)
    (hb : (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hvhs : (LinearMap.range (G34RetainedPeriodPin.frame period 1 c u).toLinearMap).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E) :
    ∃ ρ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref,
      (Matrix.toLin' (wtr_toMat 4 (period u))).graph.map
          (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) ≤
        (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (period u))).map
          (ρ.toLinearMap.baseChange ℂ ∘ₗ
            (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) := by
  have hle := top_frame_graph_le_lifted slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension period u hb hvhs
  have hbre : ∀ j, 0 < ((⟨_, hb⟩ : boundary_punctured 17).val j).re :=
    fun j ↦ slit_scaled_re_pos slitPin hu j
  obtain ⟨ρ, hρ⟩ := top_transported_eq_model slitPin seed mark period filtration_eq ⟨_, hb⟩ hbre
    (boundary_cover 17 (boundary_principalLift ⟨_, hb⟩))
    (boundary_cover_principalLift _) _
  have hu' : (fun j ↦ ((D).radius : ℂ) * (⟨_, hb⟩ : boundary_punctured 17).val j) = u := by
    funext j
    change ((D).radius : ℂ) * (u j / ((D).radius : ℂ)) = u j
    rw [slit_radius_eq_one slitPin, one_mul, div_one]
  rw [hu'] at hρ
  exact ⟨ρ, hle.trans_eq hρ⟩

#print axioms retained_model_eigen_gram
#print axioms retained_model_eigen_gram_inl
#print axioms slit_scaled_re_pos
#print axioms slitPatch_germ_isOpen
#print axioms top_principalLift_coord
#print axioms top_untwist_intertwine
#print axioms top_untwist_injective
#print axioms top_frame_graph_le_lifted
#print axioms top_transported_eq_model
#print axioms top_frame_le_model

end G34TwoChartTop

end HodgeLean.Foundations.Program.G34Native
