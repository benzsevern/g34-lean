module

public import HodgeLean.Foundations.Library.Families.TentMovePortMatchedTransverse
public import HodgeLean.Foundations.Program.BraidBridgesThreeIsotopy
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedProofs

@[expose] public section

/-! # Tent moves of `b65x_round`: proofs

One round of tent pushes `b65x_round c v R` with well separated centres agrees with the summed tent
displacement `tentPlane c (c + v) R`; the regularity, orientation and pairing-transport statements
then follow from the general tent-data port of the B6 chain (`TentMovePort*.lean`).
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families

open HodgeLean.Foundations.Program
open Manifold
open scoped Manifold ContDiff

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

namespace TentMoveProofs

theorem round_admissible {n : ℕ} (c : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j)) : tentAdmissible c R :=
  ⟨hR, fun i j hij ↦ Metric.closedBall_disjoint_closedBall (by linarith [hsep i j hij])⟩

theorem round_polydisc {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hv : ∀ j, ‖v j‖ < R) :
    (fun j ↦ c j + v j) ∈ tentPolydisc c R := fun j ↦ by
  simpa [Metric.mem_ball, dist_eq_norm] using hv j

theorem tent_mem_closedBall {c v z : ℂ} {R : ℝ} (hR : 0 < R) (hv : ‖v‖ < R)
    (hz : z ∈ Metric.closedBall c R) : b65x_tent c v R z ∈ Metric.closedBall c R := by
  rw [Metric.mem_closedBall] at hz ⊢
  have hs0 : 0 ≤ max 0 (1 - dist z c / R) := le_max_left _ _
  have hs : max 0 (1 - dist z c / R) = 1 - dist z c / R :=
    max_eq_right (by rw [sub_nonneg, div_le_one hR]; exact hz)
  calc dist (b65x_tent c v R z) c
      ≤ dist z c + ‖(max 0 (1 - dist z c / R)) • v‖ := by
        rw [b65x_tent, dist_eq_norm, dist_eq_norm, add_sub_right_comm]
        exact norm_add_le _ _
    _ = dist z c + max 0 (1 - dist z c / R) * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs0]
    _ ≤ dist z c + max 0 (1 - dist z c / R) * R := by gcongr
    _ = R := by rw [hs, sub_mul, div_mul_cancel₀ _ hR.ne', one_mul]; ring

theorem pushList_of_mem {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv : ∀ j, ‖v j‖ < R) (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j)) (j : Fin n)
    (l : List (Fin n)) (hl : l.Nodup) (z : ℂ) (hz : z ∈ Metric.closedBall (c j) R) :
    b65x_pushList c v R l z = if j ∈ l then b65x_tent (c j) (v j) R z else z := by
  induction l generalizing z with
  | nil => simp [b65x_pushList]
  | cons k l ih =>
    have hkl : k ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    change b65x_pushList c v R l (b65x_tent (c k) (v k) R z) = _
    by_cases hjk : j = k
    · subst hjk
      rw [ih hl' _ (tent_mem_closedBall hR (hv j) hz), if_neg hkl, if_pos (by simp)]
    · have hfar : R ≤ dist z (c k) := by
        have h1 := hsep j k hjk
        have h2 := dist_triangle (c j) z (c k)
        rw [Metric.mem_closedBall] at hz
        rw [dist_comm (c j) z] at h2
        linarith
      rw [b65x_tent_of_le hR hfar, ih hl' z hz]
      simp [hjk]

end TentMoveProofs

theorem tentMove_round_eq_tentPlane_aux {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv : ∀ j, ‖v j‖ < R) (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j)) :
    b65x_round c v R = tentPlane c (fun j ↦ c j + v j) R := by
  have hb := TentMoveProofs.round_admissible c hR hsep
  funext z
  by_cases hz : ∃ j, z ∈ Metric.closedBall (c j) R
  · obtain ⟨j, hj⟩ := hz
    rw [b65x_round, TentMoveProofs.pushList_of_mem c v hR hv hsep j _
        (List.nodup_finRange n) z hj, if_pos (List.mem_finRange j),
      TentMovePort.tm_plane_eq_single c _ hb j z hj, b65x_tent]
    simp
  · push_neg at hz
    have hfar : ∀ j, R < dist z (c j) := fun j ↦ by
      simpa only [Metric.mem_closedBall, not_le] using hz j
    rw [b65x_round, b65x_pushList_of_far c v hR _ (fun j _ ↦ (hfar j).le)]
    exact (TentMovePort.tm_plane_eventually_id c _ hb z hfar).eq_of_nhds.symm

theorem tentMove_regular_open_dense_aux {n : ℕ} (c : Fin n → ℂ) (R : ℝ) :
    IsOpen {z : ℂ | ∀ j, z ≠ c j ∧ dist z (c j) ≠ R} ∧
      Dense {z : ℂ | ∀ j, z ≠ c j ∧ dist z (c j) ≠ R} := by
  let U : Fin n → Set ℂ := fun j ↦ {c j}ᶜ ∩ (Metric.sphere (c j) R)ᶜ
  have ho : ∀ j, IsOpen (U j) := fun j ↦
    isOpen_compl_singleton.inter Metric.isClosed_sphere.isOpen_compl
  have hd : ∀ j, Dense (U j) := fun j ↦
    (dense_compl_singleton (c j)).inter_of_isOpen_left
      (interior_eq_empty_iff_dense_compl.mp (interior_sphere' _ _))
      isOpen_compl_singleton
  have he : {z : ℂ | ∀ j, z ≠ c j ∧ dist z (c j) ≠ R} = ⋂ j, U j := by
    ext z
    simp [U, dist_eq_norm]
  rw [he]
  exact ⟨isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho hd⟩

/-- Port of `b6m_sphere_regular_open_dense` (`HurwitzFamilyMarkedB62cSphere.lean:16`), from
`tentMove_regular_open_dense_aux`. -/
theorem TentMovePort.tm_sphere_regular_open_dense {n : ℕ} (b : Fin n → ℂ) (r : ℝ) :
    IsOpen {x : OnePoint ℂ | ∃ z : ℂ, (z : OnePoint ℂ) = x ∧
      ∀ i, z ≠ b i ∧ dist z (b i) ≠ r} ∧
    Dense {x : OnePoint ℂ | ∃ z : ℂ, (z : OnePoint ℂ) = x ∧
      ∀ i, z ≠ b i ∧ dist z (b i) ≠ r} := by
  have he : {x : OnePoint ℂ | ∃ z : ℂ, (z : OnePoint ℂ) = x ∧
      ∀ i, z ≠ b i ∧ dist z (b i) ≠ r} =
      ((↑) : ℂ → OnePoint ℂ) ''
        {z : ℂ | ∀ i, z ≠ b i ∧ dist z (b i) ≠ r} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    exact exists_congr fun z ↦ and_comm
  rw [he]
  exact ⟨OnePoint.isOpenMap_coe _ (tentMove_regular_open_dense_aux b r).1,
    OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe
      (tentMove_regular_open_dense_aux b r).2⟩

theorem tentMove_regular_orientation_aux {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv : ∀ j, ‖v j‖ < R) (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j)) (z : ℂ)
    (hz : ∀ j, z ≠ c j ∧ dist z (c j) ≠ R) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map (b65x_round c v R)) (z : OnePoint ℂ) ∧
      ∀ a d : ℂ, SignType.sign (b3_orient ℂ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map (b65x_round c v R)) (z : OnePoint ℂ) a)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map (b65x_round c v R)) (z : OnePoint ℂ) d)) =
        SignType.sign (b3_orient ℂ a d) := by
  rw [tentMove_round_eq_tentPlane_aux c v hR hv hsep]
  exact TentMovePort.tm_sphere_regular_orientation c _
    (TentMoveProofs.round_admissible c hR hsep) (TentMoveProofs.round_polydisc c v hv) z hz

attribute [local instance] b3Forms_isManifold_real in
theorem tentMove_matched_transverse_representatives_aux {C D : Type}
    [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace ℂ C] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [IsManifold 𝓘(ℂ, ℂ) ω D]
    [T2Space C] [T2Space D] [CompactSpace C] [CompactSpace D]
    [ConnectedSpace C] [ConnectedSpace D]
    {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R) (hv : ∀ j, ‖v j‖ < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j))
    (f : C → OnePoint ℂ) (k : D → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (hk : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k)
    (hfn : ∃ x y, f x ≠ f y) (hkn : ∃ x y, k x ≠ k y)
    (e : C ≃ₜ D) (he : ∀ x, k (e x) = OnePoint.map (b65x_round c v R) (f x))
    (Γ Δ : b3_SmoothLoop ℂ C) :
    ∃ γ : b3_SmoothLoop ℂ C, ∃ γ' : b3_SmoothLoop ℂ D,
    ∃ δ : b3_SmoothLoop ℂ C, ∃ δ' : b3_SmoothLoop ℂ D,
      (∀ s, γ'.1 s = e (γ.1 s)) ∧ (∀ s, δ'.1 s = e (δ.1 s)) ∧
      b3_period ℂ C γ = b3_period ℂ C Γ ∧ b3_period ℂ C δ = b3_period ℂ C Δ ∧
      b3_Transverse ℂ γ δ ∧
      ∀ s u, γ.1 s = δ.1 u → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (γ.1 s) ∧
        ∀ a d : ℂ, SignType.sign (b3_orient ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (γ.1 s) a)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (γ.1 s) d)) = SignType.sign (b3_orient ℂ a d) := by
  rw [tentMove_round_eq_tentPlane_aux c v hR hv hsep] at he
  exact TentMovePort.tm_regular_matched_transverse_representatives c _
    (TentMoveProofs.round_admissible c hR hsep) (TentMoveProofs.round_polydisc c v hv)
    f k hf hk hfn hkn e he Γ Δ

theorem tentMove_pairing_transport_aux {C D : Type}
    [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace ℂ C] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [IsManifold 𝓘(ℂ, ℂ) ω D]
    [T2Space C] [T2Space D] [CompactSpace C] [CompactSpace D]
    [ConnectedSpace C] [ConnectedSpace D]
    {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R) (hv : ∀ j, ‖v j‖ < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j))
    (f : C → OnePoint ℂ) (k : D → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (hk : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k)
    (hfn : ∃ x y, f x ≠ f y) (hkn : ∃ x y, k x ≠ k y)
    (e : C ≃ₜ D) (he : ∀ x, k (e x) = OnePoint.map (b65x_round c v R) (f x))
    (P : b6m_H1 C →ₗ[ℤ] b3_periodLattice ℂ C)
    (hP : ∀ γ : b3_SmoothLoop ℂ C, P (b6m_loopClass C γ) = b3_latticePeriod ℂ C γ)
    (S : b6m_H1 D →ₗ[ℤ] b3_periodLattice ℂ D)
    (hS : ∀ δ : b3_SmoothLoop ℂ D, S (b6m_loopClass D δ) = b3_latticePeriod ℂ D δ)
    (QC : LinearMap.BilinForm ℤ (b3_periodLattice ℂ C)) (hQC : b3_IsIntersectionForm ℂ QC)
    (QD : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D)) (hQD : b3_IsIntersectionForm ℂ QD)
    (x y : b6m_H1 C) :
    QD (S (b6m_H1Equiv e x)) (S (b6m_H1Equiv e y)) = QC (P x) (P y) := by
  rw [tentMove_round_eq_tentPlane_aux c v hR hv hsep] at he
  exact TentMovePort.tm_filling_pairing_transport c _
    (TentMoveProofs.round_admissible c hR hsep) (TentMoveProofs.round_polydisc c v hv)
    f k hf hk hfn hkn e he P hP S hS QC hQC QD hQD x y

theorem tentMove_pairing_transport_step_aux {C D₁ D₂ : Type}
    [TopologicalSpace C] [TopologicalSpace D₁] [TopologicalSpace D₂]
    [ChartedSpace ℂ C] [ChartedSpace ℂ D₁] [ChartedSpace ℂ D₂]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [IsManifold 𝓘(ℂ, ℂ) ω D₁] [IsManifold 𝓘(ℂ, ℂ) ω D₂]
    [T2Space C] [T2Space D₁] [T2Space D₂]
    [CompactSpace C] [CompactSpace D₁] [CompactSpace D₂]
    [ConnectedSpace C] [ConnectedSpace D₁] [ConnectedSpace D₂]
    {n : ℕ} (c v₁ v₂ : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv₁ : ∀ j, ‖v₁ j‖ < R) (hv₂ : ∀ j, ‖v₂ j‖ < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j))
    (f : C → OnePoint ℂ) (k₁ : D₁ → OnePoint ℂ) (k₂ : D₂ → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (hk₁ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k₁)
    (hk₂ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k₂)
    (hfn : ∃ x y, f x ≠ f y) (hk₁n : ∃ x y, k₁ x ≠ k₁ y) (hk₂n : ∃ x y, k₂ x ≠ k₂ y)
    (κ₁ : C ≃ₜ D₁) (hκ₁ : ∀ x, k₁ (κ₁ x) = OnePoint.map (b65x_round c v₁ R) (f x))
    (κ₂ : C ≃ₜ D₂) (hκ₂ : ∀ x, k₂ (κ₂ x) = OnePoint.map (b65x_round c v₂ R) (f x))
    (P : b6m_H1 C →ₗ[ℤ] b3_periodLattice ℂ C)
    (hP : ∀ γ : b3_SmoothLoop ℂ C, P (b6m_loopClass C γ) = b3_latticePeriod ℂ C γ)
    (S₁ : b6m_H1 D₁ →ₗ[ℤ] b3_periodLattice ℂ D₁)
    (hS₁ : ∀ δ : b3_SmoothLoop ℂ D₁, S₁ (b6m_loopClass D₁ δ) = b3_latticePeriod ℂ D₁ δ)
    (S₂ : b6m_H1 D₂ →ₗ[ℤ] b3_periodLattice ℂ D₂)
    (hS₂ : ∀ δ : b3_SmoothLoop ℂ D₂, S₂ (b6m_loopClass D₂ δ) = b3_latticePeriod ℂ D₂ δ)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ C)) (hQ : b3_IsIntersectionForm ℂ Q)
    (Q₁ : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D₁)) (hQ₁ : b3_IsIntersectionForm ℂ Q₁)
    (Q₂ : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D₂)) (hQ₂ : b3_IsIntersectionForm ℂ Q₂)
    (x y : b6m_H1 D₁) :
    Q₂ (S₂ (b6m_H1Equiv (κ₁.symm.trans κ₂) x)) (S₂ (b6m_H1Equiv (κ₁.symm.trans κ₂) y)) =
      Q₁ (S₁ x) (S₁ y) := by
  have hH : ∀ z, b6m_H1Equiv (κ₁.symm.trans κ₂) (b6m_H1Equiv κ₁ z) = b6m_H1Equiv κ₂ z := by
    intro z
    rw [← b6m_H1Equiv_trans_aux, ← b6m_H1Equiv_symm_aux, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  obtain ⟨x', rfl⟩ := (b6m_H1Equiv κ₁).surjective x
  obtain ⟨y', rfl⟩ := (b6m_H1Equiv κ₁).surjective y
  rw [hH, hH,
    tentMove_pairing_transport_aux c v₂ hR hv₂ hsep f k₂ hf hk₂ hfn hk₂n κ₂ hκ₂
      P hP S₂ hS₂ Q hQ Q₂ hQ₂ x' y',
    tentMove_pairing_transport_aux c v₁ hR hv₁ hsep f k₁ hf hk₁ hfn hk₁n κ₁ hκ₁
      P hP S₁ hS₁ Q hQ Q₁ hQ₁ x' y']

end HodgeLean.Foundations.Library.Families
