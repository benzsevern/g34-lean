module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualSlitSchmidFrames
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentTransversalActual
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriods
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFlatFiltrationContinuation
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistedEigenFrames

/-! # Degeneration unit U4 at the actual slit datum (S2 supply, step 1)

At the actual slit datum `SlitD := rootData slitComparison.data`:
`boundary_untwisted_inf_eigenspace_frames` applied at `V := (SlitD).variation`,
`z₀ := fun _ ↦ (SlitD).reference`, `p := 1`, `u₀ := 0`, with the frames
`g34_actual_slit_schmid_frames`. Every input of that theorem is supplied here:

* `J`, `hJ`: the flat rational action `A` of the field `flat_quadratic_action` of the slit pin
  `G34ActualPins.slitComparison` (not redefined). At the reference fibre its complexification is
  `marked_diagonal_operator SlitD` (`marked_slit_rational_operator_reference`).
* `hF`: `A` stabilises `F¹` on the positive slit (`marked_slit_rational_operator_preserves`, through
  the comparison), hence at every punctured point (`boundary_flat_preserves_filtration_of_open`).
* `hquad`: `A ∘ A = -3` (the Prym action has `J² = -3`), so `(A − a)(A − b) = 0` with
  `a := root = hp_embed ω = i√3` and `b := -root`. The root `a` is the one `LeftEig` uses.
* `hr`: rank `4`, on a neighbourhood of `0` only. On the positive slit the eigen-meet has rank `4`
  (`untwisted_inf_eigenspace_finrank_of_flat`, Weil-type Hodge numbers `(4,4)`). The eigen-meet
  rank of U3's frames is locally constant near `0` (`BoundaryUntwistedEigenFrames.
  eigen_inf_finrank_eventually_eq`), and every neighbourhood of `0` contains a positive-slit point
  `(δ, …, δ)`, so the rank is `4` on a neighbourhood `t ∩ U` of `0`; U4 (b) is applied there.

Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology
open HodgeLean.Foundations.Program
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local notation "SlitD" => MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data
set_option quotPrecheck false in
local notation "zRef" => (fun _ : Fin 17 ↦ (SlitD).reference)
local notation "bRef" => (boundary_cover 17 zRef)
local notation "root" => hp_embed QuadraticAlgebra.omega

namespace ActualSlitEigenFrames

set_option maxHeartbeats 400000 in
/-- The eigenvalue `root = hp_embed ω = i√3` squares to `-3`.
Source: the definition of `hp_embed` (`ω ↦ i√3`). -/
theorem root_mul_self : root * root = -3 := by
  have h1 : hp_embed QuadraticAlgebra.omega = Complex.I * (Real.sqrt 3 : ℂ) := by
    simp [hp_embed]
  have hs : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [h1]
  linear_combination ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * Complex.I_sq - hs

set_option maxHeartbeats 400000 in
/-- The two roots `root` and `-root` differ.
Source: `root_mul_self`. -/
theorem root_ne_neg : root ≠ -root := by
  intro h
  have h0 : root = 0 := by linear_combination h / 2
  have h3 := root_mul_self
  rw [h0, mul_zero] at h3
  norm_num at h3

set_option maxHeartbeats 400000 in
/-- Conjugating an operator with square `-3` by a linear equivalence keeps the square `-3`.
Source: `LinearEquiv.apply_symm_apply`. -/
theorem conj_mul_self {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (e : M ≃ₗ[ℚ] N) (J : N →ₗ[ℚ] N) (hJ : J.comp J = (-3 : ℚ) • LinearMap.id) (v : M) :
    (e.symm.toLinearMap ∘ₗ J ∘ₗ e.toLinearMap) ((e.symm.toLinearMap ∘ₗ J ∘ₗ e.toLinearMap) v) =
      (-3 : ℚ) • v := by
  have h := LinearMap.congr_fun hJ (e v)
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [h, map_smul, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 400000 in
/-- Every open neighbourhood of `0` inside the unit polydisc contains a covered point whose
coordinates are all real and positive (the point `(δ, …, δ)`, `δ > 0` small).
Source: `Metric.isOpen_iff`, `boundary_cover_principalLift`. -/
theorem exists_positive_cover_mem (G : Set (Fin 17 → ℂ)) (hG : IsOpen G)
    (h0 : (0 : Fin 17 → ℂ) ∈ G) (hdisc : ∀ u ∈ G, ∀ j, ‖u j‖ < 1) :
    ∃ z : Fin 17 → ℍ, (boundary_cover 17 z).val ∈ G ∧
      ∀ j, 0 < ((boundary_cover 17 z).val j).re := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG 0 h0
  let v : Fin 17 → ℂ := fun _ ↦ ((ε / 2 : ℝ) : ℂ)
  have hv : v ∈ G := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    intro j
    show ‖((ε / 2 : ℝ) : ℂ)‖ < ε
    rw [Complex.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  have hpunct : v ∈ boundary_punctured 17 := by
    show ∀ j, v j ∈ e1_punctured
    intro j
    show 0 < ‖v j‖ ∧ ‖v j‖ < 1
    exact ⟨norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (half_pos hε).ne'), hdisc v hv j⟩
  have hcov : (boundary_cover 17 (boundary_principalLift ⟨v, hpunct⟩)).val = v :=
    congrArg Subtype.val (boundary_cover_principalLift ⟨v, hpunct⟩)
  refine ⟨boundary_principalLift ⟨v, hpunct⟩, ?_, fun j ↦ ?_⟩
  · rw [hcov]
    exact hv
  · rw [hcov]
    show 0 < ((ε / 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    exact half_pos hε

end ActualSlitEigenFrames

set_option maxHeartbeats 400000 in
/-- The inputs `J`, `hJ`, `hF`, `hquad` of U4 (b) at the actual slit datum: the flat rational action
of the slit pin is flat, matches the Prym action through the comparison on the positive slit,
complexifies at the reference fibre to `marked_diagonal_operator`, stabilises `F¹` at every
punctured point, and satisfies the split quadratic with roots `root = i√3` and `-root`. Source: G34
v1.5, §3, Lemma 3.3 (`J² = -3`) and the proof of Lemma 3.5 (`lem:constancy`: the field acts by flat
endomorphisms), citation not checked against the text; `G34SlitComparisonPin.flat_quadratic_action`,
`marked_slit_rational_operator_reference`, `marked_slit_rational_operator_preserves`,
`boundary_flat_preserves_filtration_of_open`. -/
theorem g34_actual_slit_eigen_inputs :
    ∃ A : ∀ b, Module.End ℚ ((SlitD).variation.L.fiber b),
      (∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : (SlitD).variation.L.fiber b),
        (SlitD).variation.L.transport γ (A b x) = A d ((SlitD).variation.L.transport γ x)) ∧
      (∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        (SlitD).compare b hb (A b x) =
          (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
            (markedRootPlumbingSelector markedRootPlumbingExponent
              ⟨_, (SlitD).chart_mem b hb⟩)).W.J ((SlitD).compare b hb x)) ∧
      (A bRef).baseChange ℂ = marked_diagonal_operator SlitD ∧
      (∀ b, ∀ x ∈ (SlitD).variation.F 1 b, (A b).baseChange ℂ x ∈ (SlitD).variation.F 1 b) ∧
      ∀ x : (SlitD).variation.L.cFiber bRef,
        (A bRef).baseChange ℂ ((A bRef).baseChange ℂ x - (-root) • x) =
          root • ((A bRef).baseChange ℂ x - (-root) • x) := by
  obtain ⟨A, hflat, hmark⟩ := G34ActualPins.slitComparison.flat_quadratic_action
  have hslit (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
      A b = marked_slit_rational_operator (SlitD) b hb := by
    apply LinearMap.ext
    intro y
    exact (((SlitD).compare b hb).symm_apply_apply (A b y)).symm.trans
      (congrArg ((SlitD).compare b hb).symm (hmark b hb y))
  have hA : (A bRef).baseChange ℂ = marked_diagonal_operator SlitD :=
    (congrArg (LinearMap.baseChange ℂ) (hslit bRef (SlitD).reference_pos)).trans
      (marked_slit_rational_operator_reference (SlitD))
  let S : Set (boundary_punctured 17) := {b | ∀ j, 0 < (b.val j).re}
  have hS : IsOpen S := by
    have hopen : IsOpen (⋂ j : Fin 17, {b : boundary_punctured 17 | 0 < (b.val j).re}) :=
      isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
        (Complex.continuous_re.comp ((continuous_apply j).comp continuous_subtype_val))
    convert hopen using 1
    ext b
    simp only [S, Set.mem_setOf_eq, Set.mem_iInter]
  have hne : S.Nonempty := ⟨bRef, (SlitD).reference_pos⟩
  have hslitF : ∀ b ∈ S, ∀ x ∈ (SlitD).variation.F 1 b,
      (A b).baseChange ℂ x ∈ (SlitD).variation.F 1 b := by
    intro b hb
    rw [hslit b hb]
    exact marked_slit_rational_operator_preserves (SlitD) b hb
  have hF : ∀ b, ∀ x ∈ (SlitD).variation.F 1 b,
      (A b).baseChange ℂ x ∈ (SlitD).variation.F 1 b :=
    boundary_flat_preserves_filtration_of_open (SlitD).variation A hflat 1 S hS hne hslitF
  have hAA : A bRef ∘ₗ A bRef = (-3 : ℚ) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hslit bRef (SlitD).reference_pos]
    refine ActualSlitEigenFrames.conj_mul_self _ _ ?_ v
    exact HodgeBlocks.WeilAction.J_sq _
  have hc : (A bRef).baseChange ℂ ∘ₗ (A bRef).baseChange ℂ = (-3 : ℂ) • LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hAA, LinearMap.baseChange_smul, LinearMap.baseChange_id]
    apply LinearMap.ext
    intro y
    rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ← IsScalarTower.algebraMap_smul ℂ (-3 : ℚ) y, map_neg, map_ofNat]
  refine ⟨A, hflat, hmark, hA, hF, fun x ↦ ?_⟩
  have h2 : (A bRef).baseChange ℂ ((A bRef).baseChange ℂ x) = (-3 : ℂ) • x :=
    LinearMap.congr_fun hc x
  rw [map_sub, map_smul, h2, smul_sub root ((A bRef).baseChange ℂ x) ((-root) • x), smul_smul,
    mul_neg, ActualSlitEigenFrames.root_mul_self, neg_neg, neg_smul, neg_smul, sub_neg_eq_add]
  abel

set_option maxHeartbeats 400000 in
/-- U4 at the actual slit datum (S2 supply, step 1): near the origin of the closed polydisc,
divisor points included, U3's eight analytic independent frames of the extended untwisted
`F¹` plane of the actual slit variation carry four analytic, pointwise independent frames of
its meet with the `root`-eigenspace (`root = hp_embed ω = i√3`, the eigenvalue of `LeftEig`) of
the reference diagonal operator. On the open set `W ∋ 0` they span `span σ(u) ⊓ E` at every
point, and `boundary_untwisted (SlitD).variation zRef z 1 ⊓ E` at every punctured point.
Source: Schmid, Invent. Math. 22 (1973), (4.12) (citation not checked against the text), through
`g34_actual_slit_schmid_frames` and `boundary_untwisted_inf_eigenspace_frames`; G34 v1.5, §8.2,
Lemma 8.3 (`lem:hodgetate`, l.496–502) and the Weil-type Hodge numbers `(4,4)`, through
`untwisted_inf_eigenspace_finrank_of_flat`; `g34_actual_slit_eigen_inputs`. -/
theorem g34_actual_slit_eigen_frames :
    ∃ W : Set (Fin 17 → ℂ), IsOpen W ∧ (0 : Fin 17 → ℂ) ∈ W ∧ (∀ u ∈ W, ∀ j, ‖u j‖ < 1) ∧
      ∃ σ : Fin 8 → (Fin 17 → ℂ) → (SlitD).variation.L.cFiber bRef,
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) W) ∧
        (∀ u ∈ W, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
        (∀ z, (boundary_cover 17 z).val ∈ W →
          Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover 17 z).val) =
            boundary_untwisted (SlitD).variation zRef z 1) ∧
      ∃ τ : Fin 4 → (Fin 17 → ℂ) → (SlitD).variation.L.cFiber bRef,
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) W) ∧
        (∀ u ∈ W, LinearIndependent ℂ (fun i ↦ τ i u) ∧
          Submodule.span ℂ (Set.range fun i ↦ τ i u) =
            Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
              Module.End.eigenspace (marked_diagonal_operator SlitD) root) ∧
        ∀ z, (boundary_cover 17 z).val ∈ W →
          Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
            boundary_untwisted (SlitD).variation zRef z 1 ⊓
              Module.End.eigenspace (marked_diagonal_operator SlitD) root := by
  obtain ⟨A, hflat, hmark, hA, hF, hquad⟩ := g34_actual_slit_eigen_inputs
  obtain ⟨U, h0, hdisc, σ, hσ, hli, hspan⟩ := g34_actual_slit_schmid_frames
  have hσc : ∀ i, ContinuousOn (fun u ↦ d1_coord _ (σ i u)) (U : Set (Fin 17 → ℂ)) :=
    fun i ↦ (hσ i).continuousOn
  -- stability of `span σ(u)` under the reference operator at points with no zero coordinate
  have hstab0 : ∀ u ∈ (U : Set (Fin 17 → ℂ)), (∀ j, u j ≠ 0) → ∀ i,
      (A bRef).baseChange ℂ (σ i u) ∈ Submodule.span ℂ (Set.range fun i ↦ σ i u) := by
    intro u hu hu0 i
    have hpunct : u ∈ boundary_punctured 17 := by
      show ∀ j, u j ∈ e1_punctured
      intro j
      show 0 < ‖u j‖ ∧ ‖u j‖ < 1
      exact ⟨norm_pos_iff.mpr (hu0 j), hdisc u hu j⟩
    have hz : (boundary_cover 17 (boundary_principalLift ⟨u, hpunct⟩)).val = u :=
      congrArg Subtype.val (boundary_cover_principalLift ⟨u, hpunct⟩)
    have hsp := hspan (boundary_principalLift ⟨u, hpunct⟩) (by rw [hz]; exact hu)
    rw [hz] at hsp
    rw [hsp]
    apply boundary_untwisted_stable_of_flat (SlitD).variation A hflat 1 zRef _ (hF _)
    rw [← hsp]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hstab := BoundaryUntwistedEigenFrames.span_stable_of_coords_ne_zero
    ((A bRef).baseChange ℂ) (U : Set (Fin 17 → ℂ)) U.isOpen σ hσc hli hstab0
  have hev := BoundaryUntwistedEigenFrames.eigen_inf_finrank_eventually_eq
    ((A bRef).baseChange ℂ) root (-root) ActualSlitEigenFrames.root_ne_neg hquad
    (U : Set (Fin 17 → ℂ)) U.isOpen σ hσc hli hstab 0 h0
  obtain ⟨t, ht, htopen, h0t⟩ := mem_nhds_iff.mp hev
  -- a positive-slit point of `t ∩ U`, where the eigen-meet has rank four
  obtain ⟨zv, hzvG, hzvpos⟩ := ActualSlitEigenFrames.exists_positive_cover_mem
    (t ∩ (U : Set (Fin 17 → ℂ))) (htopen.inter U.isOpen) ⟨h0t, h0⟩
    (fun u hu ↦ hdisc u hu.2)
  have h4 := G34PlaneTransversalActual.untwisted_inf_eigenspace_finrank_of_flat (SlitD) A hflat hmark zv hzvpos
  rw [← hA] at h4
  have hrv : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i ↦ σ i
      (boundary_cover 17 zv).val) ⊓ Module.End.eigenspace ((A bRef).baseChange ℂ) root) = 4 := by
    rw [hspan zv hzvG.2]
    exact h4
  have hrank : ∀ z, (boundary_cover 17 z).val ∈ t ∩ (U : Set (Fin 17 → ℂ)) →
      Module.finrank ℂ ↥(boundary_untwisted (SlitD).variation zRef z 1 ⊓
        Module.End.eigenspace ((A bRef).baseChange ℂ) root) = 4 := by
    intro z hz
    rw [← hspan z hz.2]
    exact (ht hz.1).trans ((ht hzvG.1).symm.trans hrv)
  obtain ⟨W, hW, h0W, hWsub, τ, hτ, hτW, hτspan⟩ :=
    boundary_untwisted_inf_eigenspace_frames (SlitD).variation A hflat 1 zRef
      (fun z ↦ hF (boundary_cover 17 z)) root (-root) ActualSlitEigenFrames.root_ne_neg hquad
      (t ∩ (U : Set (Fin 17 → ℂ))) (htopen.inter U.isOpen) (fun u hu ↦ hdisc u hu.2) σ
      (fun i ↦ (hσ i).mono Set.inter_subset_right) (fun u hu ↦ hli u hu.2)
      (fun z hz ↦ hspan z hz.2) hrank 0 ⟨h0t, h0⟩
  refine ⟨W, hW, h0W, fun u hu ↦ hdisc u (hWsub hu).2, σ,
    fun i ↦ (hσ i).mono fun u hu ↦ (hWsub hu).2, fun u hu ↦ hli u (hWsub hu).2,
    fun z hz ↦ hspan z (hWsub hz).2, τ, hτ, ?_, ?_⟩
  · rw [← hA]
    exact hτW
  · rw [← hA]
    exact hτspan

#print axioms ActualSlitEigenFrames.root_mul_self
#print axioms ActualSlitEigenFrames.exists_positive_cover_mem
#print axioms g34_actual_slit_eigen_inputs
#print axioms g34_actual_slit_eigen_frames

end HodgeLean.Foundations.Program.G34Native
