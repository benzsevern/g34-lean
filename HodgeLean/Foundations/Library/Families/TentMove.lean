module

public import HodgeLean.Foundations.Library.Families.TentMoveProofs

@[expose] public section

/-! # Tent moves of `b65x_round`: regularity, orientation and pairing transport (Route E, Units E1, E2)

Implication from tent data with `0 < R`, `‖v j‖ < R` and `3R`-separated centres to: (E1) the regular set of
`OnePoint.map (b65x_round c v R)` is open and dense, and the move is real differentiable and orientation
preserving there; (E2) any homeomorphism `e` of compact Riemann surfaces lifting the move through nonconstant
holomorphic maps to the sphere preserves the intersection pairing of period classes, with matched transverse
representatives; and the chart-step form used by Unit E4. The homeomorphism `e` is never smoothed. Not claimed:
the common-window charts covering `centredSphereMove` (Unit E3), the walk statement `compactMove_pairing`
(Unit E4) or the flatness consumer (Unit E5).
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families

open HodgeLean.Foundations.Program
open Manifold
open scoped Manifold ContDiff

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- One round of tent pushes with well separated centres is the summed tent displacement.
Source: `b65x_round` (`BraidBridgesThreeIsotopy.lean:164`) and `b6t_plane` (`HurwitzTransportDefs.lean:38`);
disjoint supports, as in `b65x_pushList_centre` (`BraidBridgesThreeIsotopy.lean:140`). -/
theorem tentMove_round_eq_tentPlane {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv : ∀ j, ‖v j‖ < R) (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j)) :
    b65x_round c v R = tentPlane c (fun j ↦ c j + v j) R :=
  tentMove_round_eq_tentPlane_aux c v hR hv hsep

example {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv : ∀ j, ‖v j‖ < R) (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j)) :
    b65x_round c v R = tentPlane c (fun j ↦ c j + v j) R :=
  tentMove_round_eq_tentPlane c v hR hv hsep

/-- The regular set of a tent move (off the centres and the circles of radius `R`) is open and dense.
Port of `b6m_plane_regular_open_dense` (`HurwitzFamilyMarkedB62cRadial.lean:14`), stated once (the sphere
form `TentMovePort.tm_sphere_regular_open_dense` is derived from it).
Source: Guillemin–Pollack, *Differential Topology*, Ch. 1 §1 (finite unions of circles are nowhere dense). -/
theorem tentMove_regular_open_dense {n : ℕ} (c : Fin n → ℂ) (R : ℝ) :
    IsOpen {z : ℂ | ∀ j, z ≠ c j ∧ dist z (c j) ≠ R} ∧
      Dense {z : ℂ | ∀ j, z ≠ c j ∧ dist z (c j) ≠ R} :=
  tentMove_regular_open_dense_aux c R

example {n : ℕ} (c : Fin n → ℂ) (R : ℝ) :
    IsOpen {z : ℂ | ∀ j, z ≠ c j ∧ dist z (c j) ≠ R} ∧
      Dense {z : ℂ | ∀ j, z ≠ c j ∧ dist z (c j) ≠ R} :=
  tentMove_regular_open_dense c R

/-- At a regular point a tent move of the sphere is real differentiable and preserves orientation.
Port of `b6m_sphere_regular_orientation` (`HurwitzFamilyMarkedB62cSphere.lean:60`).
Source: Guillemin–Pollack, *Differential Topology*, Ch. 1 §1 and Ch. 3 §2 (orientation-preserving local
diffeomorphisms); the rank-one sign `b6m_orient_sign_rankOne` (`HurwitzFamilyMarkedB62cOrientation.lean:54`). -/
theorem tentMove_regular_orientation {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv : ∀ j, ‖v j‖ < R) (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j)) (z : ℂ)
    (hz : ∀ j, z ≠ c j ∧ dist z (c j) ≠ R) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map (b65x_round c v R)) (z : OnePoint ℂ) ∧
      ∀ a d : ℂ, SignType.sign (b3_orient ℂ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map (b65x_round c v R)) (z : OnePoint ℂ) a)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map (b65x_round c v R)) (z : OnePoint ℂ) d)) =
        SignType.sign (b3_orient ℂ a d) :=
  tentMove_regular_orientation_aux c v hR hv hsep z hz

example {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv : ∀ j, ‖v j‖ < R) (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j)) (z : ℂ)
    (hz : ∀ j, z ≠ c j ∧ dist z (c j) ≠ R) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map (b65x_round c v R)) (z : OnePoint ℂ) ∧
      ∀ a d : ℂ, SignType.sign (b3_orient ℂ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map (b65x_round c v R)) (z : OnePoint ℂ) a)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map (b65x_round c v R)) (z : OnePoint ℂ) d)) =
        SignType.sign (b3_orient ℂ a d) :=
  tentMove_regular_orientation c v hR hv hsep z hz

attribute [local instance] b3Forms_isManifold_real in
/-- A lift `e` of a tent move has matched transverse smooth representatives of any two period classes, with
`e` orientation preserving at every crossing.
Port of `b6m_regular_matched_transverse_representatives` (`HurwitzFamilyMarkedB62cMatchedTransverse.lean:90`).
Source: Guillemin–Pollack, *Differential Topology*, Ch. 2 §3 (transversality) and Ch. 3 §3.
Paper: G34 v1.5 (`weil-qsqrt3-v1.5`), §3.2, Lemma 3.5 (`lem:constancy`, tex:209-215), proof: "E is flat;
parallel transport is a K-isometry". The paper has no tent pushes; the tent-move route is this
formalization's proof of that flatness. -/
theorem tentMove_matched_transverse_representatives {C D : Type}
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
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (γ.1 s) d)) = SignType.sign (b3_orient ℂ a d) :=
  tentMove_matched_transverse_representatives_aux c v hR hv hsep f k hf hk hfn hkn e he Γ Δ

attribute [local instance] b3Forms_isManifold_real in
example {C D : Type}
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
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (γ.1 s) d)) = SignType.sign (b3_orient ℂ a d) :=
  tentMove_matched_transverse_representatives c v hR hv hsep f k hf hk hfn hkn e he Γ Δ

/-- A lift of a tent move through nonconstant holomorphic maps to the sphere preserves the intersection pairing.
Port of `b6m_filling_pairing_transport` (`HurwitzFamilyMarkedB62cMatchedTransverse.lean:160`).
Source: Guillemin–Pollack, *Differential Topology*, Ch. 3 §3 (oriented intersection numbers are invariant
under orientation-preserving diffeomorphisms); Farkas–Kra, *Riemann Surfaces*, 2nd ed., Ch. III.
Paper: G34 v1.5 (`weil-qsqrt3-v1.5`), §3.2, Lemma 3.5 (`lem:constancy`, tex:209-215), proof: "E is flat;
parallel transport is a K-isometry". The paper has no tent pushes; the tent-move route is this
formalization's proof of that flatness. -/
theorem tentMove_pairing_transport {C D : Type}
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
    QD (S (b6m_H1Equiv e x)) (S (b6m_H1Equiv e y)) = QC (P x) (P y) :=
  tentMove_pairing_transport_aux c v hR hv hsep f k hf hk hfn hkn e he P hP S hS QC hQC QD hQD x y

example {C D : Type}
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
    QD (S (b6m_H1Equiv e x)) (S (b6m_H1Equiv e y)) = QC (P x) (P y) :=
  tentMove_pairing_transport c v hR hv hsep f k hf hk hfn hkn e he P hP S hS QC hQC QD hQD x y

/-- Chart step of Unit E4: for two lifts `κ₁`, `κ₂` of tent moves about the same centres from one surface, the
transition `κ₁⁻¹ ≫ κ₂` preserves the intersection pairing.
Source: Farb–Margalit, *A Primer on Mapping Class Groups*, §6.1 (orientation-preserving homeomorphisms preserve
the algebraic intersection form); functoriality `b6m_H1Equiv_trans_aux`, `b6m_H1Equiv_symm_aux`.
Paper: G34 v1.5 (`weil-qsqrt3-v1.5`), §3.2, Lemma 3.5 (`lem:constancy`, tex:209-215), proof: "E is flat;
parallel transport is a K-isometry". The paper has no tent pushes; the tent-move route is this
formalization's proof of that flatness. -/
theorem tentMove_pairing_transport_step {C D₁ D₂ : Type}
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
      Q₁ (S₁ x) (S₁ y) :=
  tentMove_pairing_transport_step_aux c v₁ v₂ hR hv₁ hv₂ hsep f k₁ k₂ hf hk₁ hk₂ hfn hk₁n hk₂n κ₁
    hκ₁ κ₂ hκ₂ P hP S₁ hS₁ S₂ hS₂ Q hQ Q₁ hQ₁ Q₂ hQ₂ x y

example {C D₁ D₂ : Type}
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
      Q₁ (S₁ x) (S₁ y) :=
  tentMove_pairing_transport_step c v₁ v₂ hR hv₁ hv₂ hsep f k₁ k₂ hf hk₁ hk₂ hfn hk₁n hk₂n κ₁ hκ₁
    κ₂ hκ₂ P hP S₁ hS₁ S₂ hS₂ Q hQ Q₁ hQ₁ Q₂ hQ₂ x y

end HodgeLean.Foundations.Library.Families
