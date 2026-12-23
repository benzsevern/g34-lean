module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoSpeed

@[expose] public section

/-!
# Smoothness of the squared speed

The squared speed `Re tr(N⁻¹ Aᴴ N A)` of a holomorphic map into the period domain is a rational
expression in the entries of the Gram matrix `N` of the Hodge form and of the matrix `A` of the
tangent vector. Both are real-analytic in the base point: the Weil operator is assembled from
the projections along the conjugate steps, and these and the tangent vector are formulas in
holomorphic frames.
-/

noncomputable section

open Module Set Topology
open scoped TensorProduct ComplexConjugate InnerProductSpace ContDiff Matrix

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section MatCalc

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {k : WithTop ℕ∞} {x : X}

omit [DecidableEq ι] in
theorem PeriodDomainGeometryGeo_contDiffAt_mul {M N : X → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiffAt ℝ k (fun y ↦ M y i j) x)
    (hN : ∀ i j, ContDiffAt ℝ k (fun y ↦ N y i j) x) (i j : ι) :
    ContDiffAt ℝ k (fun y ↦ (M y * N y) i j) x := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ ↦ (hM i l).mul (hN l j)

omit [DecidableEq ι] in
theorem PeriodDomainGeometryGeo_contDiffAt_conjTranspose {M : X → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiffAt ℝ k (fun y ↦ M y i j) x) (i j : ι) :
    ContDiffAt ℝ k (fun y ↦ (M y)ᴴ i j) x := by
  simp only [Matrix.conjTranspose_apply]
  exact Complex.conjCLE.contDiff.contDiffAt.comp x (hM j i)

omit [Fintype ι] [DecidableEq ι] in
theorem PeriodDomainGeometryGeo_contDiffAt_transpose {M : X → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiffAt ℝ k (fun y ↦ M y i j) x) (i j : ι) :
    ContDiffAt ℝ k (fun y ↦ (M y)ᵀ i j) x := hM j i

theorem PeriodDomainGeometryGeo_contDiffAt_det {M : X → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiffAt ℝ k (fun y ↦ M y i j) x) :
    ContDiffAt ℝ k (fun y ↦ (M y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
    (contDiffAt_prod (fun i _ ↦ hM (σ i) i))

theorem PeriodDomainGeometryGeo_contDiffAt_inv {M : X → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiffAt ℝ k (fun y ↦ M y i j) x) (hdet : (M x).det ≠ 0) (i j : ι) :
    ContDiffAt ℝ k (fun y ↦ (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((PeriodDomainGeometryGeo_contDiffAt_det hM).inv hdet).mul ?_
  refine PeriodDomainGeometryGeo_contDiffAt_det fun i' j' ↦ ?_
  simp only [Matrix.updateRow_apply]
  split_ifs <;> first | exact contDiffAt_const | exact hM i' j'

omit [DecidableEq ι] in
theorem PeriodDomainGeometryGeo_contDiffAt_re_trace {M : X → Matrix ι ι ℂ}
    (hM : ∀ i j, ContDiffAt ℝ k (fun y ↦ M y i j) x) :
    ContDiffAt ℝ k (fun y ↦ (M y).trace.re) x := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Complex.reCLM.contDiff.contDiffAt.comp x (ContDiffAt.sum fun i _ ↦ hM i i)

end MatCalc

section Gram

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

/-- The Gram matrix of the Hodge form at a point of the period domain is invertible. -/
theorem PeriodDomainGeometryGeo_det_gram_ne_zero {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) : (d1b_gram n Q G).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  set b := Module.finBasis ℂ (ℂ ⊗[ℚ] V)
  set x := ∑ i, star (v i) • b i
  have hform : d1b_hodgeForm n Q G x x = ∑ i, star (v i) * (d1b_gram n Q G *ᵥ v) i := by
    simp only [x, d1b_hodgeForm, map_sum, map_smul, map_smulₛₗ, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, d1b_gram, Matrix.of_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
    ring
  have hx0 : d1b_hodgeNormSq n Q G x = 0 := by
    rw [d1b_hodgeNormSq, hform, hv]; simp
  have hx : x = 0 := by
    by_contra hx
    exact (PeriodDomainGeometryGeo_hodgeNormSq_pos n Q f hG hx).ne' hx0
  apply hv0
  ext i
  have := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ star (v i)) hx i
  simpa using this

end Gram

section Ops

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ} {k : WithTop ℕ∞}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryGeo_contDiffAt_linear {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [FiniteDimensional ℂ Y] (L : Y →ₗ[ℂ] ℂ) {T : ℂ → Y} {z : ℂ}
    (hT : ContDiffAt ℝ k T z) : ContDiffAt ℝ k (fun w ↦ L (T w)) z :=
  ((LinearMap.toContinuousLinearMap L).restrictScalars ℝ).contDiff.contDiffAt.comp z hT

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryGeo_contDiffAt_leftInv {m : ℕ}
    {F : ℂ → EuclideanSpace ℂ (Fin m) →L[ℂ] EV} {z : ℂ} (hF : ContDiffAt ℝ k F z)
    (hinj : Function.Injective (F z)) :
    ContDiffAt ℝ k (fun w ↦ PeriodDomainGeometryGeo_leftInv (F w)) z :=
  PeriodDomainGeometryGeo_contDiffAt_comp
    (PeriodDomainGeometryGeo_contDiffAt_inverse
      (PeriodDomainGeometryGeo_contDiffAt_comp (PeriodDomainGeometryGeo_contDiffAt_adjoint hF) hF)
      (PeriodDomainGeometryGeo_isUnit_gramOp hinj))
    (PeriodDomainGeometryGeo_contDiffAt_adjoint hF)

theorem PeriodDomainGeometryGeo_contDiffAt_hodgeOp {P : ℂ → EV →L[ℂ] EV} {z : ℂ}
    (hP : ContDiffAt ℝ k P z) :
    ContDiffAt ℝ k (fun w ↦ PeriodDomainGeometryGeo_hodgeOp Q (P w)) z := by
  unfold PeriodDomainGeometryGeo_hodgeOp
  exact (PeriodDomainGeometryGeo_contDiffAt_comp
    (PeriodDomainGeometryGeo_contDiffAt_comp hP contDiffAt_const) hP).add
    (contDiffAt_const.sub hP)

/-- The operator `hodgeOp` of a step of a point of the period domain is invertible. -/
theorem PeriodDomainGeometryGeo_isUnit_hodgeOp {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) (r : ℤ) :
    IsUnit (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G r))) := by
  have hG' := PeriodDomainGeometryGeo_mem_compactDual hG
  have hc : IsCompl (G r) (((Q.baseChange ℂ).orthogonal (G r)).map (sigmaQ V)) := by
    rw [PeriodDomainGeometryGeo_orth_eq hG' r]; exact hG.1.hodge.isCompl r
  exact (PeriodDomainGeometryGeo_isCompl_iff_hodgeOp Q (G r)
    (PeriodDomainGeometryGeo_dim_orth hG' r)).mp hc

/-- Along a frame, the projection along the conjugate step is smooth. -/
theorem PeriodDomainGeometryGeo_contDiffAt_obl (Φ : ℂ → d1b_Flag V) {W : Set ℂ} (hW : IsOpen W)
    {z : ℂ} (hz : z ∈ W) (hD : ∀ w ∈ W, Φ w ∈ d1_PeriodDomain n Q f) {r : ℤ} {m : ℕ}
    {F : ℂ → EuclideanSpace ℂ (Fin m) →L[ℂ] EV} (hF : ContDiffAt ℝ k F z)
    (hFinj : ∀ w ∈ W, Function.Injective (F w))
    (hFrange : ∀ w ∈ W, LinearMap.range (F w : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) =
      (Φ w r).map (d1b_euclid V).toLinearMap) :
    ContDiffAt ℝ k (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z := by
  have hP : ContDiffAt ℝ k (fun w ↦ (F w).comp (PeriodDomainGeometryGeo_leftInv (F w))) z :=
    PeriodDomainGeometryGeo_contDiffAt_comp hF
      (PeriodDomainGeometryGeo_contDiffAt_leftInv hF (hFinj z hz))
  have heq : (fun w ↦ Ring.inverse (PeriodDomainGeometryGeo_hodgeOp Q
      ((F w).comp (PeriodDomainGeometryGeo_leftInv (F w)))) *
        ((F w).comp (PeriodDomainGeometryGeo_leftInv (F w))) * PeriodDomainGeometryGeo_herm Q)
      =ᶠ[𝓝 z] fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r := by
    filter_upwards [hW.mem_nhds hz] with w hw
    rw [PeriodDomainGeometryGeo_obl,
      (PeriodDomainGeometryGeo_step_facts (hD w hw) r (hFinj w hw) (hFrange w hw)).1]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq.symm
  have hu : IsUnit (PeriodDomainGeometryGeo_hodgeOp Q
      ((F z).comp (PeriodDomainGeometryGeo_leftInv (F z)))) := by
    rw [← (PeriodDomainGeometryGeo_step_facts (hD z hz) r (hFinj z hz) (hFrange z hz)).1]
    exact PeriodDomainGeometryGeo_isUnit_hodgeOp (hD z hz) r
  exact PeriodDomainGeometryGeo_contDiffAt_comp (PeriodDomainGeometryGeo_contDiffAt_comp
    (PeriodDomainGeometryGeo_contDiffAt_inverse (PeriodDomainGeometryGeo_contDiffAt_hodgeOp hP) hu)
    hP) contDiffAt_const

end Ops

section Speed

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

variable (Q) in
/-- An entry of the Gram matrix of the Hodge form, as a linear function of the Weil operator.
Source: Horn--Johnson, *Matrix Analysis*, §7.2 (Gram matrices). -/
def PeriodDomainGeometryGeo_gramL (i j : Fin (finrank ℂ (ℂ ⊗[ℚ] V))) :
    (EV →L[ℂ] EV) →ₗ[ℂ] ℂ :=
  ((Q.baseChange ℂ).flip (sigmaQ V (Module.finBasis ℂ (ℂ ⊗[ℚ] V) j))) ∘ₗ
    (d1b_euclid V).symm.toLinearMap ∘ₗ
      (ContinuousLinearMap.apply ℂ EV (d1b_euclid V (Module.finBasis ℂ (ℂ ⊗[ℚ] V) i))).toLinearMap

example (i j : Fin (finrank ℂ (ℂ ⊗[ℚ] V))) : (EV →L[ℂ] EV) →ₗ[ℂ] ℂ :=
  PeriodDomainGeometryGeo_gramL Q i j

variable (V) in
/-- An entry of the matrix of an endomorphism, as a linear function of its Euclidean form.
Source: Horn--Johnson, *Matrix Analysis*, §0.2 (matrix of a linear map in a basis). -/
def PeriodDomainGeometryGeo_tanL (i j : Fin (finrank ℂ (ℂ ⊗[ℚ] V))) :
    (EV →L[ℂ] EV) →ₗ[ℂ] ℂ :=
  (Module.finBasis ℂ (ℂ ⊗[ℚ] V)).coord i ∘ₗ (d1b_euclid V).symm.toLinearMap ∘ₗ
    (ContinuousLinearMap.apply ℂ EV (d1b_euclid V (Module.finBasis ℂ (ℂ ⊗[ℚ] V) j))).toLinearMap

example (i j : Fin (finrank ℂ (ℂ ⊗[ℚ] V))) : (EV →L[ℂ] EV) →ₗ[ℂ] ℂ :=
  PeriodDomainGeometryGeo_tanL V i j

theorem PeriodDomainGeometryGeo_gram_eq {G : d1b_Flag V} (hD : G ∈ d1_PeriodDomain n Q f)
    {a c : ℤ} (ha : G a = ⊤) (hc : G c = ⊥) (i j : Fin (finrank ℂ (ℂ ⊗[ℚ] V))) :
    d1b_gram n Q G i j =
      PeriodDomainGeometryGeo_gramL Q i j (PeriodDomainGeometryGeo_weilE n Q a c G) := by
  have hG' := PeriodDomainGeometryGeo_mem_compactDual hD
  have h := PeriodDomainGeometryGeo_weilE_eq hD hG' ha hc
    (fun p _ ↦ PeriodDomainGeometryGeo_isUnit_hodgeOp hD p) (Module.finBasis ℂ _ i)
  simp only [PeriodDomainGeometryGeo_gramL, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply, h,
    LinearEquiv.symm_apply_apply, LinearMap.flip_apply]
  rfl

theorem PeriodDomainGeometryGeo_toMatrix_theta_symm (T : EV →L[ℂ] EV)
    (i j : Fin (finrank ℂ (ℂ ⊗[ℚ] V))) :
    LinearMap.toMatrix (Module.finBasis ℂ (ℂ ⊗[ℚ] V)) (Module.finBasis ℂ (ℂ ⊗[ℚ] V))
      ((PeriodDomainGeometryGeo_theta V).symm T) i j = PeriodDomainGeometryGeo_tanL V i j T := by
  set b := Module.finBasis ℂ (ℂ ⊗[ℚ] V)
  have h : PeriodDomainGeometryGeo_theta V ((PeriodDomainGeometryGeo_theta V).symm T)
      (d1b_euclid V (b j)) = d1b_euclid V ((PeriodDomainGeometryGeo_theta V).symm T
        ((d1b_euclid V).symm (d1b_euclid V (b j)))) := rfl
  rw [AlgEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h
  rw [LinearMap.toMatrix_apply]
  simp only [PeriodDomainGeometryGeo_tanL, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply,
    Basis.coord_apply, h, LinearEquiv.symm_apply_apply, b]

/-- **The squared speed is smooth.** -/
theorem PeriodDomainGeometryGeo_speedSq_contDiffOn (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hU : IsOpen U) (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) :
    ContDiffOn ℝ 2 (d1b_speedSq n Q Φ) U := by
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  have h₀ := PeriodDomainGeometryGeo_mem_compactDual (hD z₀ hz₀)
  have hDc : ∀ w ∈ U, Φ w ∈ d1b_CompactDual n Q f := fun w hw ↦
    PeriodDomainGeometryGeo_mem_compactDual (hD w hw)
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c₀, hc₀⟩ := h₀.1.separated
  set c := max a c₀
  have hc : Φ z₀ c = ⊥ := PeriodDomainGeometryGeo_eq_bot_of_le h₀ h₀ hc₀ (le_max_right _ _)
  have haw : ∀ w ∈ U, Φ w a = ⊤ := fun w hw ↦
    PeriodDomainGeometryGeo_eq_top_of_le h₀ (hDc w hw) ha le_rfl
  have hcw : ∀ w ∈ U, Φ w c = ⊥ := fun w hw ↦
    PeriodDomainGeometryGeo_eq_bot_of_le h₀ (hDc w hw) hc le_rfl
  set L := (c - a).toNat
  have hL : a + (L : ℤ) = c := by have : a ≤ c := le_max_left _ _; omega
  choose m W F hWo hzW hWU hFω hFinj hFrange using
    fun r ↦ PeriodDomainGeometryGeo_frame_data Φ hz₀ (hΦ r)
  have hFc : ∀ r, ContDiffAt ℝ 2 (F r) z₀ := fun r ↦
    (((hFω r).contDiffAt ((hWo r).mem_nhds (hzW r))).restrict_scalars ℝ).of_le le_top
  have hF'c : ∀ r, ContDiffAt ℝ 2 (fun w ↦ deriv (F r) w) z₀ := fun r ↦
    ((((hFω r).deriv_of_isOpen (hWo r) le_top).contDiffAt
      ((hWo r).mem_nhds (hzW r))).restrict_scalars ℝ).of_le le_top
  have hobl : ∀ r, ContDiffAt ℝ 2 (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z₀ := fun r ↦
    PeriodDomainGeometryGeo_contDiffAt_obl Φ (hWo r) (hzW r) (fun w hw ↦ hD w (hWU r hw))
      (hFc r) (hFinj r) (hFrange r)
  -- the Gram matrix
  have hgram : ∀ i j, ContDiffAt ℝ 2 (fun w ↦ d1b_gram n Q (Φ w) i j) z₀ := by
    intro i j
    have hwe : ContDiffAt ℝ 2 (fun w ↦ PeriodDomainGeometryGeo_weilE n Q a c (Φ w)) z₀ := by
      unfold PeriodDomainGeometryGeo_weilE
      exact ContDiffAt.sum fun p _ ↦ ((hobl p).sub (hobl (p + 1))).const_smul _
    refine (PeriodDomainGeometryGeo_contDiffAt_linear (PeriodDomainGeometryGeo_gramL Q i j)
      hwe).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz₀] with w hw
    exact PeriodDomainGeometryGeo_gram_eq (hD w hw) (haw w hw) (hcw w hw) i j
  -- the tangent matrix
  set W' := U ∩ ⋂ r ∈ Finset.range L, W (a + r)
  have hW'o : IsOpen W' := hU.inter (isOpen_biInter_finset fun r _ ↦ hWo (a + r))
  have hzW' : z₀ ∈ W' := ⟨hz₀, Set.mem_iInter₂.mpr fun r _ ↦ hzW (a + r)⟩
  have htan : ∀ i j, ContDiffAt ℝ 2 (fun w ↦ LinearMap.toMatrix (Module.finBasis ℂ _)
      (Module.finBasis ℂ _) (d1b_tangent Q Φ w) i j) z₀ := by
    intro i j
    have hT : ContDiffAt ℝ 2 (fun w ↦ PeriodDomainGeometryGeo_tangentOp Q (Φ w) a L m
        (fun r ↦ F r w) (fun r ↦ deriv (F r) w)) z₀ := by
      unfold PeriodDomainGeometryGeo_tangentOp
      refine ContDiffAt.sum fun k _ ↦ ?_
      exact PeriodDomainGeometryGeo_contDiffAt_comp
        (PeriodDomainGeometryGeo_contDiffAt_comp (contDiffAt_const.sub (hobl _))
          (PeriodDomainGeometryGeo_contDiffAt_comp (hF'c _)
            (PeriodDomainGeometryGeo_contDiffAt_comp
              (PeriodDomainGeometryGeo_contDiffAt_leftInv (hFc _) (hFinj _ z₀ (hzW _)))
              (hobl _))))
        ((hobl _).sub (hobl _))
    refine (PeriodDomainGeometryGeo_contDiffAt_linear (PeriodDomainGeometryGeo_tanL V i j)
      hT).congr_of_eventuallyEq ?_
    filter_upwards [hW'o.mem_nhds hzW'] with w hw
    have hwr : ∀ k ∈ Finset.range L, w ∈ W (a + k) := fun k hk ↦ Set.mem_iInter₂.mp hw.2 k hk
    rw [PeriodDomainGeometryGeo_tangent_eq Φ hU hΦ hD hw.1 (haw w hw.1) (hL ▸ hcw w hw.1) m F W
      (fun k _ ↦ hWo _) hwr
      (fun k hk ↦ ((hFω _).differentiableOn (by simp)).differentiableAt
        ((hWo _).mem_nhds (hwr k hk)))
      (fun k _ ↦ hFinj _) (fun k _ ↦ hFrange _), PeriodDomainGeometryGeo_toMatrix_theta_symm]
  -- assembly
  have hdet : (d1b_gram n Q (Φ z₀))ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact PeriodDomainGeometryGeo_det_gram_ne_zero (hD z₀ hz₀)
  have hNt := PeriodDomainGeometryGeo_contDiffAt_transpose hgram
  have hNi := PeriodDomainGeometryGeo_contDiffAt_inv hNt hdet
  unfold d1b_speedSq d1b_gsNormSq
  exact PeriodDomainGeometryGeo_contDiffAt_re_trace
    (PeriodDomainGeometryGeo_contDiffAt_mul (PeriodDomainGeometryGeo_contDiffAt_mul
      (PeriodDomainGeometryGeo_contDiffAt_mul hNi
        (PeriodDomainGeometryGeo_contDiffAt_conjTranspose htan)) hNt) htan)

end Speed

end HodgeLean.Foundations.Program
