module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualSlitEigenFrames

@[expose] public section

/-!
# Schmid and eigen frames at any slit pin (unit G5d): proofs

One `_aux` body per statement of `ActualSlitFramesAnyPin`. Each body is the body of the
corresponding theorem at the old slit pin (`ActualSlitSchmidFrames.lean`,
`ActualSlitEigenFrames.lean`), with the pin made a parameter `P` and the unipotence input `hT`
made a binder. The public wrappers are in `ActualSlitFramesAnyPin`.
-/

noncomputable section

open Filter Topology
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Papers.G34.G34ActualSlitFramesAnyPin

set_option hygiene false in
local notation "SlitD" => MarkedPhiPoweredTransportSplit.rootData P.data
set_option hygiene false in
set_option quotPrecheck false in
local notation "zRef" => (fun _ : Fin 17 ↦ (SlitD).reference)
set_option hygiene false in
local notation "bRef" => (boundary_cover 17 zRef)
local notation "root" => hp_embed QuadraticAlgebra.omega

set_option maxHeartbeats 400000 in
/-- Body of `slit_schmid_frames_of_nilpotent`. -/
theorem slit_schmid_frames_of_nilpotent_aux (P : G34SlitComparisonPin)
    (hT : ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (SlitD).variation (fun _ ↦ (SlitD).reference) j).toLinearMap
        - 1)) :
    ∃ U : TopologicalSpace.Opens (Fin 17 → ℂ), (0 : Fin 17 → ℂ) ∈ U ∧
      (∀ u ∈ U, ∀ j, ‖u j‖ < 1) ∧
      ∃ σ : Fin 8 → (Fin 17 → ℂ) →
          (SlitD).variation.L.cFiber (boundary_cover 17 fun _ ↦ (SlitD).reference),
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) U) ∧
        (∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
        (∀ z, (boundary_cover 17 z).val ∈ U →
          Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover 17 z).val) =
            boundary_untwisted (SlitD).variation (fun _ ↦ (SlitD).reference) z 1) := by
  obtain ⟨U, h0, hdisc, σ, hσ, hli, hspan⟩ :=
    schmid_polydisc_extension_aux (n := 17) (by norm_num) (SlitD).variation
      (fun _ ↦ (SlitD).reference)
      ((SlitD).lattice (boundary_cover 17 fun _ ↦ (SlitD).reference))
      (boundary_monodromy_integralLattice_of_flat _ (SlitD).lattice (SlitD).lattice_fg
        (SlitD).lattice_span (SlitD).lattice_flat (fun _ ↦ (SlitD).reference))
      hT 1 0 (by simp)
  let e := finCongr (MarkedFullSlitColumns.reference_hodge_finrank (SlitD))
  refine ⟨U, h0, hdisc, fun i u ↦ σ (e.symm i) u, fun i ↦ hσ (e.symm i),
    fun u hu ↦ (hli u hu).comp _ e.symm.injective, fun z hz ↦ ?_⟩
  rw [← hspan z hz]
  exact congrArg (Submodule.span ℂ) (e.symm.surjective.range_comp fun i ↦ σ i _)

set_option maxHeartbeats 400000 in
/-- Body of `slit_eigen_inputs`. -/
theorem slit_eigen_inputs_aux (P : G34SlitComparisonPin) :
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
  obtain ⟨A, hflat, hmark⟩ := P.flat_quadratic_action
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
/-- Body of `slit_eigen_frames_of_nilpotent`. -/
theorem slit_eigen_frames_of_nilpotent_aux (P : G34SlitComparisonPin)
    (hT : ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (SlitD).variation (fun _ ↦ (SlitD).reference) j).toLinearMap
        - 1)) :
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
  obtain ⟨A, hflat, hmark, hA, hF, hquad⟩ := slit_eigen_inputs_aux P
  obtain ⟨U, h0, hdisc, σ, hσ, hli, hspan⟩ := slit_schmid_frames_of_nilpotent_aux P hT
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
  have h4 := G34PlaneTransversalActual.untwisted_inf_eigenspace_finrank_of_flat (SlitD) A hflat
    hmark zv hzvpos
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

end HodgeLean.Papers.G34.G34ActualSlitFramesAnyPin
