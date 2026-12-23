module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryAstCurvPart1

@[expose] public section

noncomputable section
open Module Set Topology Laplacian
open scoped TensorProduct Matrix ComplexOrder Matrix.Norms.Frobenius
namespace HodgeLean.Foundations.Program
open HodgeBlocks
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

set_option maxRecDepth 2048 in
/-- The Laplacian of a Hodge step projection along a holomorphic period map. -/
theorem PeriodDomainGeometryFA_obl_laplacian
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) (r : ℤ) :
    let P := PeriodDomainGeometryGeo_obl Q (Φ z) r
    let A := PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z)
    let B := PeriodDomainGeometryFA_conjOperator A
    Δ (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z =
      4 * (P * B * (1 - P) * A * P - (1 - P) * A * P * B * (1 - P)) := by
  letI : CompleteSpace (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) := PiLp.completeSpace _ _
  letI : CompleteSpace ((EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))))) :=
    ContinuousLinearMap.instCompleteSpace (𝕜₁ := ℂ) (𝕜₂ := ℂ) (σ := RingHom.id ℂ)
      (E := (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))))) (F := (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))))
  obtain ⟨O, T, hO, hzO, hOU, hT, hTz, hdT, hmap⟩ :=
    PeriodDomainGeometryFA_local_frame Φ hU hhol hD hz
  let P := PeriodDomainGeometryGeo_obl Q (Φ z) r
  let C := PeriodDomainGeometryFA_conjOperator (V := V)
  have hC1 : C 1 = 1 := PeriodDomainGeometryFA_conjOperator_one
  have hcont : ContinuousAt (fun w ↦ T w * P + C (T w) * (1 - P)) z :=
    ((hT z hzO).continuousAt.mul_const P).add
      ((C.continuous.continuousAt.comp (hT z hzO).continuousAt).mul_const (1 - P))
  have hu : ∀ᶠ w in 𝓝 z, IsUnit (T w * P + C (T w) * (1 - P)) := by
    have hopen : IsOpen {A : (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) | IsUnit A} := Units.isOpen
    apply hcont (hopen.mem_nhds _)
    simp only [hTz, hC1, one_mul, add_sub_cancel]
    exact isUnit_one
  have heq : (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) =ᶠ[𝓝 z]
      (fun w ↦ T w * P * Ring.inverse (T w * P + C (T w) * (1 - P))) := by
    filter_upwards [hO.mem_nhds hzO, hu] with w hw huw
    exact PeriodDomainGeometryFA_obl_split_frame (hD z hz) (hD w (hOU hw))
      (T w) (hmap w hw) r huw
  have hCI : ∀ A, C (Complex.I • A) = -Complex.I • C A := by
    intro A
    exact (PeriodDomainGeometryFA_conjOperator_smul Complex.I A).trans
      (congrArg (fun c : ℂ ↦ c • C A) (show star Complex.I = -Complex.I from Complex.conj_I))
  rw [(InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds]
  have h := PeriodDomainGeometryFA_analytic_split_laplacian (R := (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))))) C hC1 hCI T z P (hT z hzO) hTz
  rw [hdT.deriv] at h
  exact h

set_option maxRecDepth 2048 in
/-- The real derivative of a Hodge step projection along a holomorphic period map. -/
theorem PeriodDomainGeometryFA_obl_fderiv
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) (r : ℤ) (v : ℂ) :
    let P := PeriodDomainGeometryGeo_obl Q (Φ z) r
    let A := PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z)
    let B := PeriodDomainGeometryFA_conjOperator A
    fderiv ℝ (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z v =
      (1 - P) * (v • A) * P - P * (star v • B) * (1 - P) := by
  letI : CompleteSpace (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) := PiLp.completeSpace _ _
  letI : CompleteSpace ((EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))))) :=
    ContinuousLinearMap.instCompleteSpace (𝕜₁ := ℂ) (𝕜₂ := ℂ) (σ := RingHom.id ℂ)
      (E := (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))))) (F := (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))))
  obtain ⟨O, T, hO, hzO, hOU, hT, hTz, hdT, hmap⟩ :=
    PeriodDomainGeometryFA_local_frame Φ hU hhol hD hz
  let P := PeriodDomainGeometryGeo_obl Q (Φ z) r
  let C := PeriodDomainGeometryFA_conjOperator (V := V)
  have hC1 : C 1 = 1 := PeriodDomainGeometryFA_conjOperator_one
  have hcont : ContinuousAt (fun w ↦ T w * P + C (T w) * (1 - P)) z :=
    ((hT z hzO).continuousAt.mul_const P).add
      ((C.continuous.continuousAt.comp (hT z hzO).continuousAt).mul_const (1 - P))
  have hu : ∀ᶠ w in 𝓝 z, IsUnit (T w * P + C (T w) * (1 - P)) := by
    have hopen : IsOpen {A : (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) | IsUnit A} := Units.isOpen
    apply hcont (hopen.mem_nhds _)
    simp only [hTz, hC1, one_mul, add_sub_cancel]
    exact isUnit_one
  have heq : (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) =ᶠ[𝓝 z]
      (fun w ↦ T w * P * Ring.inverse (T w * P + C (T w) * (1 - P))) := by
    filter_upwards [hO.mem_nhds hzO, hu] with w hw huw
    exact PeriodDomainGeometryFA_obl_split_frame (hD z hz) (hD w (hOU hw))
      (T w) (hmap w hw) r huw
  have hdF (u : ℂ) : fderiv ℝ T z u =
      u • PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z) := by
    rw [(hT z hzO).differentiableAt.fderiv_restrictScalars ℝ]
    change fderiv ℂ T z u = _
    rw [fderiv_eq_smul_deriv, hdT.deriv]
  have hdK (u : ℂ) : fderiv ℝ (fun w ↦ C (T w)) z u =
      star u • C (PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z)) := by
    have ht := C.hasFDerivAt.comp z ((hT z hzO).differentiableAt.restrictScalars ℝ).hasFDerivAt
    change fderiv ℝ (C ∘ T) z u = _
    rw [ht.fderiv]
    change C (fderiv ℝ T z u) = _
    rw [hdF]
    exact PeriodDomainGeometryFA_conjOperator_smul _ _
  rw [heq.fderiv_eq]
  have h := PeriodDomainGeometryFA_split_frame_fderiv (R := (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))))
    T (fun w ↦ C (T w)) z v P ((hT z hzO).differentiableAt.restrictScalars ℝ)
    (C.differentiableAt.comp z ((hT z hzO).differentiableAt.restrictScalars ℝ))
    hTz (by rw [hTz, hC1])
  rw [hdF, hdK] at h
  exact h

/-- A Hodge step projection selects the pieces at or above its index. -/
theorem PeriodDomainGeometryFA_obl_apply_piece
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) (r p : ℤ)
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ d1_hodgePiece n G (p, n - p)) :
    PeriodDomainGeometryGeo_obl Q G r (d1b_euclid V x) =
      if r ≤ p then d1b_euclid V x else 0 := by
  change ℤ → Submodule ℂ (ℂ ⊗[ℚ] V) at G
  rw [d1hs_hodgePiece_of_eq (show p + (n - p) = n by omega)] at hx
  split_ifs with h
  · exact (PeriodDomainGeometryGeo_obl_facts hG r).1 x (hG.1.hodge.antitone h hx.1)
  · apply (PeriodDomainGeometryGeo_obl_facts hG r).2 x
    exact Submodule.map_mono (hG.1.hodge.antitone (by omega)) hx.2

/-- The off-diagonal block of a horizontal operator is its single Hodge-piece component. -/
theorem PeriodDomainGeometryFA_horizontal_projection_block
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) (r : ℤ) :
    (1 - PeriodDomainGeometryGeo_obl Q G r) * PeriodDomainGeometryGeo_theta V X *
      PeriodDomainGeometryGeo_obl Q G r =
      PeriodDomainGeometryGeo_theta V (X * d1b_hodgeProj n G r) := by
  change ℤ → Submodule ℂ (ℂ ⊗[ℚ] V) at G
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := (d1b_euclid V).surjective v
  have hx : x ∈ ⨆ i, d1_hodgePiece n G i := by
    rw [(d1_hodgePiece_isInternal hG.1.hodge).submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction (d1_hodgePiece n G)
    (motive := fun x ↦ ((1 - PeriodDomainGeometryGeo_obl Q G r) *
      PeriodDomainGeometryGeo_theta V X * PeriodDomainGeometryGeo_obl Q G r) (d1b_euclid V x) =
      PeriodDomainGeometryGeo_theta V (X * d1b_hodgeProj n G r) (d1b_euclid V x))
    hx ?_ (by simp) (fun a b ha hb ↦ by simp only [map_add, ha, hb])
  rintro ⟨p, q⟩ y hy
  by_cases hpq : p + q = n
  swap
  · have hy0 : y = 0 := (Submodule.mem_bot ℂ).mp
      (d1_hodgePiece_supported n G (p, q) hpq ▸ hy)
    simp [hy0]
  have hq : q = n - p := by omega
  subst q
  have hxy := PeriodDomainGeometryFA_horizontal_piece hX p hy
  rw [PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply]
  change PeriodDomainGeometryGeo_theta V X
      (PeriodDomainGeometryGeo_obl Q G r (d1b_euclid V y)) -
    PeriodDomainGeometryGeo_obl Q G r (PeriodDomainGeometryGeo_theta V X
      (PeriodDomainGeometryGeo_obl Q G r (d1b_euclid V y))) =
      d1b_euclid V (X (d1b_hodgeProj n G r y))
  rw [PeriodDomainGeometryFA_obl_apply_piece hG r p hy]
  by_cases hr : r ≤ p
  · rw [if_pos hr, PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply,
      PeriodDomainGeometryFA_obl_apply_piece hG r (p - 1) hxy]
    by_cases he : r = p
    · subst p
      rw [if_neg (by omega), sub_zero,
        PeriodDomainGeometryGeo_hodgeProj_apply_of_mem n Q f hG r hy]
    · rw [if_pos (by omega), sub_self,
        PeriodDomainGeometryGeo_hodgeProj_apply_of_mem_ne n Q f hG he hy,
        map_zero, map_zero]
  · rw [if_neg hr, map_zero, map_zero, sub_self,
      PeriodDomainGeometryGeo_hodgeProj_apply_of_mem_ne n Q f hG (by omega) hy,
      map_zero, map_zero]

/-- A horizontal operator is the sum of the off-diagonal Hodge step blocks. -/
theorem PeriodDomainGeometryFA_horizontal_projection_sum
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) {c : ℤ} (hc : G c = ⊥) :
    ∑ r ∈ Finset.Icc (n - c + 1) (c - 1),
      (1 - PeriodDomainGeometryGeo_obl Q G r) * PeriodDomainGeometryGeo_theta V X *
        PeriodDomainGeometryGeo_obl Q G r = PeriodDomainGeometryGeo_theta V X := by
  classical
  simp_rw [PeriodDomainGeometryFA_horizontal_projection_block hG hX]
  rw [← map_sum, ← Finset.mul_sum]
  have hsum : ∑ r ∈ Finset.Icc (n - c + 1) (c - 1), d1b_hodgeProj n G r = 1 := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.sum_apply, Module.End.one_apply] using
      PeriodDomainGeometryGeo_sum_hodgeProj hG hc x
  rw [hsum, mul_one]

/-- The holomorphic derivative of the Hodge projections reconstructs the horizontal tangent. -/
theorem PeriodDomainGeometryFA_tangent_projection_derivatives
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hhor : d1_IsHorizontalOn ℂ Φ U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U)
    {c : ℤ} (hc : Φ z c = ⊥) :
    ∑ r ∈ Finset.Icc (n - c + 1) (c - 1),
      (fderiv ℝ (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z 1 -
        Complex.I • fderiv ℝ (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z Complex.I) =
      (2 : ℂ) • PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z) := by
  classical
  have hX := (PeriodDomainGeometryGeo_horizontal_iff_tangent Φ hU hhol hD).mp hhor z hz
  have hstep (r : ℤ) :
      fderiv ℝ (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z 1 -
        Complex.I • fderiv ℝ (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z Complex.I =
      (2 : ℂ) • ((1 - PeriodDomainGeometryGeo_obl Q (Φ z) r) *
        PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z) * PeriodDomainGeometryGeo_obl Q (Φ z) r) := by
    rw [PeriodDomainGeometryFA_obl_fderiv Φ hU hhol hD hz r 1,
      PeriodDomainGeometryFA_obl_fderiv Φ hU hhol hD hz r Complex.I]
    simp only [star_one, one_smul, show star Complex.I = -Complex.I from Complex.conj_I,
      smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul, Complex.I_mul_I,
      neg_smul, smul_neg, mul_neg, neg_mul, neg_one_smul, two_smul ℂ, sub_neg_eq_add]
    abel
  simp_rw [hstep]
  rw [← Finset.smul_sum, PeriodDomainGeometryFA_horizontal_projection_sum (hD z hz) hX hc]

/-- The mixed complex-direction derivative of a real-smooth function is its Laplacian. -/
theorem PeriodDomainGeometryFA_wirtinger_mixed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ℂ → E) (z : ℂ) (hP : ContDiffAt ℝ 2 P z) :
    let D := fun w ↦ fderiv ℝ P w 1 - Complex.I • fderiv ℝ P w Complex.I
    fderiv ℝ D z 1 + Complex.I • fderiv ℝ D z Complex.I = Δ P z := by
  have hd := (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd1 := hd.clm_apply (differentiableAt_const (1 : ℂ))
  have hdI := hd.clm_apply (differentiableAt_const Complex.I)
  have hdIs : DifferentiableAt ℝ (fun w ↦ Complex.I • fderiv ℝ P w Complex.I) z :=
    hdI.const_smul Complex.I
  dsimp only
  rw [fderiv_fun_sub hd1 hdIs, fderiv_fun_const_smul hdI]
  simp only [sub_apply, smul_apply, smul_sub, smul_smul, Complex.I_mul_I,
    neg_one_smul, sub_neg_eq_add]
  rw [PeriodDomainGeometryFA_derivative_eval P z 1 1 hP,
    PeriodDomainGeometryFA_derivative_eval P z Complex.I 1 hP,
    PeriodDomainGeometryFA_derivative_eval P z 1 Complex.I hP,
    PeriodDomainGeometryFA_derivative_eval P z Complex.I Complex.I hP]
  have hsym := hP.isSymmSndFDerivAt (by norm_num) (1 : ℂ) Complex.I
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsym]
  abel

/-- The antiholomorphic tangent derivative is a sum of Hodge projection Laplacians. -/
theorem PeriodDomainGeometryFA_tangent_mixed_projection
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hhor : d1_IsHorizontalOn ℂ Φ U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U)
    {c : ℤ} (hc : Φ z c = ⊥) :
    let A := fun w ↦ PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w)
    fderiv ℝ A z 1 + Complex.I • fderiv ℝ A z Complex.I =
      (2 : ℂ)⁻¹ • ∑ r ∈ Finset.Icc (n - c + 1) (c - 1),
        Δ (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z := by
  classical
  let P := fun r w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r
  let D := fun r w ↦ fderiv ℝ (P r) w 1 - Complex.I • fderiv ℝ (P r) w Complex.I
  let S := Finset.Icc (n - c + 1) (c - 1)
  have hP (r : ℤ) : ContDiffAt ℝ 2 (P r) z :=
    PeriodDomainGeometryFA_obl_contDiffAt Φ hhol hD hz r
  have hdD (r : ℤ) : DifferentiableAt ℝ (D r) z := by
    have hd := ((hP r).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (hd.clm_apply (differentiableAt_const _)).sub
      ((hd.clm_apply (differentiableAt_const _)).const_smul Complex.I)
  have hdS : DifferentiableAt ℝ (fun w ↦ ∑ r ∈ S, D r w) z :=
    DifferentiableAt.fun_sum fun r _ ↦ hdD r
  have heq : (fun w ↦ PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w)) =ᶠ[𝓝 z]
      (fun w ↦ (2 : ℂ)⁻¹ • ∑ r ∈ S, D r w) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hcw : Φ w c = ⊥ := PeriodDomainGeometryGeo_eq_bot_of_le
      (PeriodDomainGeometryGeo_mem_compactDual (hD z hz))
      (PeriodDomainGeometryGeo_mem_compactDual (hD w hw)) hc le_rfl
    have ht := PeriodDomainGeometryFA_tangent_projection_derivatives Φ hU hhol hhor hD hw hcw
    change _ = (2 : ℂ)⁻¹ • _
    rw [show (∑ r ∈ S, D r w) = (2 : ℂ) •
      PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w) from ht]
    simp
  have hd (v : ℂ) :
      fderiv ℝ (fun w ↦ PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w)) z v =
        (2 : ℂ)⁻¹ • ∑ r ∈ S, fderiv ℝ (D r) z v := by
    rw [heq.fderiv_eq, fderiv_fun_const_smul hdS,
      fderiv_fun_sum (fun r _ ↦ hdD r)]
    simp only [smul_apply, ContinuousLinearMap.sum_apply]
  dsimp only
  rw [hd, hd, smul_comm Complex.I (2 : ℂ)⁻¹, ← smul_add, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact PeriodDomainGeometryFA_wirtinger_mixed (P r) z (hP r)

/-- The real conjugate of a horizontal endomorphism raises the first Hodge index. -/
theorem PeriodDomainGeometryFA_horizontal_conjugate_piece
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {G : d1b_Flag V}
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) (p : ℤ)
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ d1_hodgePiece n G (p, n - p)) :
    PeriodDomainGeometryGeo_conjMap X x ∈ d1_hodgePiece n G (p + 1, n - (p + 1)) := by
  change ℤ → Submodule ℂ (ℂ ⊗[ℚ] V) at G
  have hconj (r : ℤ) (y : ℂ ⊗[ℚ] V)
      (hy : y ∈ d1_hodgePiece n G (r, n - r)) :
      sigmaQ V y ∈ d1_hodgePiece n G (n - r, n - (n - r)) := by
    have h := Submodule.mem_map_of_mem (f := sigmaQ V) hy
    rw [d1_hodgePiece_conj n G r (n - r)] at h
    simpa only [sub_sub_cancel] using h
  have h := hconj (n - p - 1) _
    (PeriodDomainGeometryFA_horizontal_piece hX (n - p) (hconj p x hx))
  simpa only [PeriodDomainGeometryGeo_conjMap_apply, show n - (n - p - 1) = p + 1 by omega] using h

/-- On a Hodge piece only two projection-curvature terms can contribute. -/
theorem PeriodDomainGeometryFA_projection_curvature_piece
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) (r p : ℤ)
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ d1_hodgePiece n G (p, n - p)) :
    let P := PeriodDomainGeometryGeo_obl Q G r
    let A := PeriodDomainGeometryGeo_theta V X
    let B := PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_conjMap X)
    (P * B * (1 - P) * A * P - (1 - P) * A * P * B * (1 - P)) (d1b_euclid V x) =
      (if r = p then d1b_euclid V (PeriodDomainGeometryGeo_conjMap X (X x)) else 0) -
      (if r = p + 1 then d1b_euclid V (X (PeriodDomainGeometryGeo_conjMap X x)) else 0) := by
  have hAx := PeriodDomainGeometryFA_horizontal_piece hX p hx
  have hBx := PeriodDomainGeometryFA_horizontal_conjugate_piece hX p hx
  have hBAx : PeriodDomainGeometryGeo_conjMap X (X x) ∈ d1_hodgePiece n G (p, n - p) := by
    simpa only [sub_add_cancel] using PeriodDomainGeometryFA_horizontal_conjugate_piece hX (p - 1) hAx
  have hABx : X (PeriodDomainGeometryGeo_conjMap X x) ∈ d1_hodgePiece n G (p, n - p) := by
    simpa only [add_sub_cancel_right] using PeriodDomainGeometryFA_horizontal_piece hX (p + 1) hBx
  dsimp only
  by_cases h₁ : r ≤ p - 1
  · have h₂ : r ≤ p := by omega
    have h₃ : r ≤ p + 1 := by omega
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.one_apply, map_sub, PeriodDomainGeometryGeo_theta_apply,
      LinearEquiv.symm_apply_apply, PeriodDomainGeometryFA_obl_apply_piece hG r p hx,
      PeriodDomainGeometryFA_obl_apply_piece hG r (p - 1) hAx,
      PeriodDomainGeometryFA_obl_apply_piece hG r (p + 1) hBx,
      PeriodDomainGeometryFA_obl_apply_piece hG r p hBAx,
      PeriodDomainGeometryFA_obl_apply_piece hG r p hABx,
      if_pos h₁, if_pos h₂, if_pos h₃, if_neg (show r ≠ p by omega),
      if_neg (show r ≠ p + 1 by omega), sub_self, map_zero, sub_zero, ite_true]
  · by_cases h₂ : r = p
    · subst r
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.one_apply, map_sub, PeriodDomainGeometryGeo_theta_apply,
        LinearEquiv.symm_apply_apply, PeriodDomainGeometryFA_obl_apply_piece hG p p hx,
        PeriodDomainGeometryFA_obl_apply_piece hG p (p - 1) hAx,
        PeriodDomainGeometryFA_obl_apply_piece hG p (p + 1) hBx,
        PeriodDomainGeometryFA_obl_apply_piece hG p p hBAx,
        PeriodDomainGeometryFA_obl_apply_piece hG p p hABx,
        if_pos (show p ≤ p from le_rfl), if_neg h₁,
        if_pos (show p ≤ p + 1 by omega), if_pos rfl,
        if_neg (show p ≠ p + 1 by omega), sub_self, map_zero, sub_zero, ite_true]
    · by_cases h₃ : r = p + 1
      · subst r
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.one_apply, map_sub, PeriodDomainGeometryGeo_theta_apply,
          LinearEquiv.symm_apply_apply, PeriodDomainGeometryFA_obl_apply_piece hG (p + 1) p hx,
          PeriodDomainGeometryFA_obl_apply_piece hG (p + 1) (p - 1) hAx,
          PeriodDomainGeometryFA_obl_apply_piece hG (p + 1) (p + 1) hBx,
          PeriodDomainGeometryFA_obl_apply_piece hG (p + 1) p hBAx,
          PeriodDomainGeometryFA_obl_apply_piece hG (p + 1) p hABx,
          if_neg (show ¬p + 1 ≤ p by omega), if_neg h₁,
          if_pos (show p + 1 ≤ p + 1 from le_rfl), if_pos rfl,
          if_neg h₂, sub_self, map_zero, sub_zero, ite_true]
      · have hp : ¬r ≤ p := by omega
        have hp1 : ¬r ≤ p + 1 := by omega
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.one_apply, map_sub, PeriodDomainGeometryGeo_theta_apply,
          LinearEquiv.symm_apply_apply, PeriodDomainGeometryFA_obl_apply_piece hG r p hx,
          PeriodDomainGeometryFA_obl_apply_piece hG r (p - 1) hAx,
          PeriodDomainGeometryFA_obl_apply_piece hG r (p + 1) hBx,
          PeriodDomainGeometryFA_obl_apply_piece hG r p hBAx,
          PeriodDomainGeometryFA_obl_apply_piece hG r p hABx,
          if_neg h₁, if_neg hp, if_neg hp1, if_neg h₂, if_neg h₃,
          sub_self, map_zero, sub_zero, ite_true]

/-- The projection-curvature blocks sum to the horizontal operator commutator. -/
theorem PeriodDomainGeometryFA_projection_curvature_sum
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) {c : ℤ} (hc : G c = ⊥) :
    let A := PeriodDomainGeometryGeo_theta V X
    let B := PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_conjMap X)
    ∑ r ∈ Finset.Icc (n - c + 1) (c - 1),
      (PeriodDomainGeometryGeo_obl Q G r * B * (1 - PeriodDomainGeometryGeo_obl Q G r) * A *
          PeriodDomainGeometryGeo_obl Q G r -
        (1 - PeriodDomainGeometryGeo_obl Q G r) * A * PeriodDomainGeometryGeo_obl Q G r * B *
          (1 - PeriodDomainGeometryGeo_obl Q G r)) = B * A - A * B := by
  classical
  change ℤ → Submodule ℂ (ℂ ⊗[ℚ] V) at G
  let A := PeriodDomainGeometryGeo_theta V X
  let B := PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_conjMap X)
  let S := Finset.Icc (n - c + 1) (c - 1)
  let K := ∑ r ∈ S,
      (PeriodDomainGeometryGeo_obl Q G r * B * (1 - PeriodDomainGeometryGeo_obl Q G r) * A *
          PeriodDomainGeometryGeo_obl Q G r -
        (1 - PeriodDomainGeometryGeo_obl Q G r) * A * PeriodDomainGeometryGeo_obl Q G r * B *
          (1 - PeriodDomainGeometryGeo_obl Q G r))
  change K = B * A - A * B
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := (d1b_euclid V).surjective v
  have hx : x ∈ ⨆ i, d1_hodgePiece n G i := by
    rw [(d1_hodgePiece_isInternal hG.1.hodge).submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction (d1_hodgePiece n G)
    (motive := fun x ↦ K (d1b_euclid V x) = (B * A - A * B) (d1b_euclid V x))
    hx ?_ (by simp) (fun a b ha hb ↦ by simp only [map_add, ha, hb])
  rintro ⟨p, q⟩ y hy
  by_cases hpq : p + q = n
  swap
  · have hy0 : y = 0 := (Submodule.mem_bot ℂ).mp
      (d1_hodgePiece_supported n G (p, q) hpq ▸ hy)
    simp [hy0]
  have hq : q = n - p := by omega
  subst q
  by_cases hp : p ∈ S
  swap
  · have hy0 : y = 0 := (Submodule.mem_bot ℂ).mp
      (PeriodDomainGeometryGeo_piece_eq_bot hG hc hp ▸ hy)
    simp [hy0]
  simp only [K, A, B, ContinuousLinearMap.sum_apply]
  simp_rw [PeriodDomainGeometryFA_projection_curvature_piece hG hX _ p hy]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', hp, ite_true,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply]
  by_cases hp1 : p + 1 ∈ S
  · rw [if_pos hp1]
  · have hBy0 : PeriodDomainGeometryGeo_conjMap X y = 0 :=
      (Submodule.mem_bot ℂ).mp (PeriodDomainGeometryGeo_piece_eq_bot hG hc hp1 ▸
        PeriodDomainGeometryFA_horizontal_conjugate_piece hX p hy)
    rw [if_neg hp1, hBy0, map_zero, map_zero]

/-- The antiholomorphic differential equation for the horizontal tangent field. -/
theorem PeriodDomainGeometryFA_tangent_commutator_equation
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hhor : d1_IsHorizontalOn ℂ Φ U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) :
    let A := fun w ↦ PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w)
    let B := PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_conjMap (d1b_tangent Q Φ z))
    fderiv ℝ A z 1 + Complex.I • fderiv ℝ A z Complex.I =
      (2 : ℂ) • (B * A z - A z * B) := by
  obtain ⟨c, hc⟩ := (hD z hz).1.hodge.separated
  have hX := (PeriodDomainGeometryGeo_horizontal_iff_tangent Φ hU hhol hD).mp hhor z hz
  have hC : PeriodDomainGeometryFA_conjOperator
      (PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z)) =
      PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_conjMap (d1b_tangent Q Φ z)) := by
    change PeriodDomainGeometryGeo_theta V
      (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm
        (PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z)))) = _
    rw [AlgEquiv.symm_apply_apply]
  dsimp only
  rw [PeriodDomainGeometryFA_tangent_mixed_projection Φ hU hhol hhor hD hz hc]
  simp_rw [PeriodDomainGeometryFA_obl_laplacian Φ hU hhol hD hz, hC]
  rw [← Finset.mul_sum, PeriodDomainGeometryFA_projection_curvature_sum (hD z hz) hX hc]
  have hfour (Y : EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) →L[ℂ]
      EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) : 4 * Y = (4 : ℂ) • Y := by
    simp only [Algebra.smul_def, map_ofNat]
  rw [hfour, smul_smul]
  norm_num

/-- Horizontal step blocks are commutators with the step projections. -/
theorem PeriodDomainGeometryFA_projection_commutator
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) (r : ℤ) :
    let P := PeriodDomainGeometryGeo_obl Q G r
    let A := PeriodDomainGeometryGeo_theta V X
    (1 - P) * A * P = A * P - P * A := by
  dsimp only
  have hz : PeriodDomainGeometryGeo_obl Q G r * PeriodDomainGeometryGeo_theta V X *
      (1 - PeriodDomainGeometryGeo_obl Q G r) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (d1b_euclid V).surjective v
    have hx : x ∈ ⨆ i, d1_hodgePiece n G i := by
      rw [(d1_hodgePiece_isInternal hG.1.hodge).submodule_iSup_eq_top]
      trivial
    refine Submodule.iSup_induction (d1_hodgePiece n G)
      (motive := fun x ↦ (PeriodDomainGeometryGeo_obl Q G r *
        PeriodDomainGeometryGeo_theta V X * (1 - PeriodDomainGeometryGeo_obl Q G r))
        (d1b_euclid V x) = 0) hx ?_ (by simp)
      (fun a b ha hb ↦ by simp only [map_add, ha, hb, add_zero])
    rintro ⟨p, q⟩ y hy
    by_cases hpq : p + q = n
    swap
    · have hy0 : y = 0 := (Submodule.mem_bot ℂ).mp
        (d1_hodgePiece_supported n G (p, q) hpq ▸ hy)
      simp [hy0]
    have hq : q = n - p := by omega
    subst q
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply]
    rw [PeriodDomainGeometryFA_obl_apply_piece hG r p hy]
    by_cases hr : r ≤ p
    · simp [hr]
    · rw [if_neg hr, sub_zero, PeriodDomainGeometryGeo_theta_apply,
        LinearEquiv.symm_apply_apply,
        PeriodDomainGeometryFA_obl_apply_piece hG r (p - 1)
          (PeriodDomainGeometryFA_horizontal_piece hX p hy), if_neg (by omega)]
  rw [mul_sub, mul_one, sub_eq_zero] at hz
  rw [sub_mul, one_mul, sub_mul, ← hz]

/-- The complex directional difference of a step projection is a tangent commutator. -/
theorem PeriodDomainGeometryFA_obl_wirtinger
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hhor : d1_IsHorizontalOn ℂ Φ U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) (r : ℤ) :
    let P := PeriodDomainGeometryGeo_obl Q (Φ z) r
    let A := PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z)
    fderiv ℝ (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z 1 -
      Complex.I • fderiv ℝ (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z Complex.I =
      (2 : ℂ) • (A * P - P * A) := by
  have hX := (PeriodDomainGeometryGeo_horizontal_iff_tangent Φ hU hhol hD).mp hhor z hz
  dsimp only
  rw [← PeriodDomainGeometryFA_projection_commutator (hD z hz) hX r,
    PeriodDomainGeometryFA_obl_fderiv Φ hU hhol hD hz r 1,
    PeriodDomainGeometryFA_obl_fderiv Φ hU hhol hD hz r Complex.I]
  simp only [star_one, one_smul, show star Complex.I = -Complex.I from Complex.conj_I,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul, Complex.I_mul_I,
    neg_smul, smul_neg, mul_neg, neg_mul, neg_one_smul, two_smul ℂ, sub_neg_eq_add]
  abel

/-- The complex directional derivative of the Weil operator is a tangent commutator. -/
theorem PeriodDomainGeometryFA_weil_wirtinger
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hhor : d1_IsHorizontalOn ℂ Φ U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) (a c : ℤ) :
    let W := fun w ↦ PeriodDomainGeometryGeo_weilE n Q a c (Φ w)
    let A := PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z)
    fderiv ℝ W z 1 - Complex.I • fderiv ℝ W z Complex.I =
      (2 : ℂ) • (A * W z - W z * A) := by
  classical
  let P := fun r w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r
  have hd (r : ℤ) : DifferentiableAt ℝ (P r) z :=
    (PeriodDomainGeometryFA_obl_contDiffAt Φ hhol hD hz r).differentiableAt (by norm_num)
  have hds (r : ℤ) : DifferentiableAt ℝ
      (fun w ↦ Iexp (2 * r - n) • (P r w - P (r + 1) w)) z :=
    ((hd r).sub (hd (r + 1))).const_smul (Iexp (2 * r - n))
  dsimp only
  unfold PeriodDomainGeometryGeo_weilE
  rw [fderiv_fun_sum (fun r _ ↦ hds r)]
  simp only [sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [fderiv_fun_const_smul ((hd r).fun_sub (hd (r + 1))) (Iexp (2 * r - n)),
    fderiv_fun_sub (hd r) (hd (r + 1))]
  simp only [smul_apply, sub_apply]
  have he : ∀ X Y Z T : EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) →L[ℂ]
      EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))),
      Iexp (2 * r - n) • (X - Y) - Complex.I • (Iexp (2 * r - n) • (Z - T)) =
      Iexp (2 * r - n) • ((X - Complex.I • Z) - (Y - Complex.I • T)) := by
    intros
    simp only [smul_sub, smul_comm Complex.I (Iexp (2 * r - n))]
    abel
  rw [he, PeriodDomainGeometryFA_obl_wirtinger Φ hU hhol hhor hD hz r,
    PeriodDomainGeometryFA_obl_wirtinger Φ hU hhol hhor hD hz (r + 1)]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub, smul_smul]
  module

/-- The horizontal tangent field is twice continuously differentiable in real coordinates. -/
theorem PeriodDomainGeometryFA_tangent_contDiffAt
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hhor : d1_IsHorizontalOn ℂ Φ U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) :
    ContDiffAt ℝ 2 (fun w ↦ PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w)) z := by
  classical
  obtain ⟨c, hc⟩ := (hD z hz).1.hodge.separated
  let P := fun r w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r
  let D := fun r w ↦ fderiv ℝ (P r) w 1 - Complex.I • fderiv ℝ (P r) w Complex.I
  let S := Finset.Icc (n - c + 1) (c - 1)
  have hP (r : ℤ) : ContDiffAt ℝ 3 (P r) z := by
    obtain ⟨m, W, F, hWo, hzW, hWU, hFω, hFinj, hFrange⟩ :=
      PeriodDomainGeometryGeo_frame_data Φ hz (hhol r)
    exact PeriodDomainGeometryGeo_contDiffAt_obl Φ hWo hzW
      (fun w hw ↦ hD w (hWU hw))
      (((hFω.contDiffAt (hWo.mem_nhds hzW)).restrict_scalars ℝ).of_le le_top)
      hFinj hFrange
  have hdD (r : ℤ) : ContDiffAt ℝ 2 (D r) z := by
    have hd := (hP r).fderiv_right (m := 2) (by norm_num)
    exact (hd.clm_apply contDiffAt_const).sub
      ((hd.clm_apply contDiffAt_const).const_smul Complex.I)
  have heq : (fun w ↦ PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w)) =ᶠ[𝓝 z]
      (fun w ↦ (2 : ℂ)⁻¹ • ∑ r ∈ S, D r w) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hcw : Φ w c = ⊥ := PeriodDomainGeometryGeo_eq_bot_of_le
      (PeriodDomainGeometryGeo_mem_compactDual (hD z hz))
      (PeriodDomainGeometryGeo_mem_compactDual (hD w hw)) hc le_rfl
    have ht := PeriodDomainGeometryFA_tangent_projection_derivatives Φ hU hhol hhor hD hw hcw
    change _ = (2 : ℂ)⁻¹ • _
    rw [show (∑ r ∈ S, D r w) = (2 : ℂ) •
      PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w) from ht]
    simp
  exact ((ContDiffAt.sum fun r _ ↦ hdD r).const_smul ((2 : ℂ)⁻¹)).congr_of_eventuallyEq heq

/-- The complex directional derivative of the Hodge form is given by the tangent action. -/
theorem PeriodDomainGeometryFA_hodgeForm_wirtinger
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hhor : d1_IsHorizontalOn ℂ Φ U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U)
    (x y : ℂ ⊗[ℚ] V) :
    let H := fun w ↦ d1b_hodgeForm n Q (Φ w) x y
    fderiv ℝ H z 1 - Complex.I * fderiv ℝ H z Complex.I =
      -4 * d1b_hodgeForm n Q (Φ z) (d1b_tangent Q Φ z x) y := by
  classical
  obtain ⟨a, ha⟩ := (hD z hz).1.hodge.exhaustive
  obtain ⟨c, hc⟩ := (hD z hz).1.hodge.separated
  let W := fun w ↦ PeriodDomainGeometryGeo_weilE n Q a c (Φ w)
  let L := ((Q.baseChange ℂ).flip (sigmaQ V y)) ∘ₗ
    (d1b_euclid V).symm.toLinearMap ∘ₗ
    (ContinuousLinearMap.apply ℂ _ (d1b_euclid V x)).toLinearMap
  let LC := (LinearMap.toContinuousLinearMap L).restrictScalars ℝ
  have hW : ContDiffAt ℝ 2 W z := by
    unfold W PeriodDomainGeometryGeo_weilE
    exact ContDiffAt.sum fun r _ ↦
      ((PeriodDomainGeometryFA_obl_contDiffAt Φ hhol hD hz r).sub
        (PeriodDomainGeometryFA_obl_contDiffAt Φ hhol hD hz (r + 1))).const_smul _
  have hWeq (w : ℂ) (hw : w ∈ U) (v : ℂ ⊗[ℚ] V) :
      W w (d1b_euclid V v) = d1b_euclid V (d1b_weil n (Φ w) v) := by
    have hzw := PeriodDomainGeometryGeo_mem_compactDual (hD z hz)
    have hww := PeriodDomainGeometryGeo_mem_compactDual (hD w hw)
    exact PeriodDomainGeometryGeo_weilE_eq (hD w hw) hww
      (PeriodDomainGeometryGeo_eq_top_of_le hzw hww ha le_rfl)
      (PeriodDomainGeometryGeo_eq_bot_of_le hzw hww hc le_rfl)
      (fun r _ ↦ PeriodDomainGeometryGeo_isUnit_hodgeOp (hD w hw) r) v
  have heq : (fun w ↦ d1b_hodgeForm n Q (Φ w) x y) =ᶠ[𝓝 z]
      (fun w ↦ LC (W w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    change d1b_hodgeForm n Q (Φ w) x y =
      (Q.baseChange ℂ) ((d1b_euclid V).symm (W w (d1b_euclid V x))) (sigmaQ V y)
    rw [hWeq w hw, LinearEquiv.symm_apply_apply]
    rfl
  have hd := (LC.hasFDerivAt.comp z (hW.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd
  dsimp only
  rw [heq.fderiv_eq, hd]
  change L (fderiv ℝ W z 1) - Complex.I • L (fderiv ℝ W z Complex.I) = _
  rw [← map_smul, ← map_sub, PeriodDomainGeometryFA_weil_wirtinger Φ hU hhol hhor hD hz]
  simp only [map_smul, map_sub, smul_eq_mul]
  have hX := (PeriodDomainGeometryGeo_horizontal_iff_tangent Φ hU hhol hD).mp hhor z hz
  dsimp only [W] at hWeq
  simp only [L, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.mul_apply, PeriodDomainGeometryGeo_theta_apply,
    hWeq z hz, LinearEquiv.symm_apply_apply, LinearMap.flip_apply,
    PeriodDomainGeometryFA_weil_horizontal (hD z hz) hX, map_neg,
    LinearMap.neg_apply, d1b_hodgeForm]
  ring
  rfl


/-- Matrix coordinates of a Euclidean endomorphism in the fixed rational-complex basis. -/
def PeriodDomainGeometryFA_matrixOperator :
    (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) →L[ℂ]
      EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) ≃ₐ[ℂ]
      Matrix (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) ℂ :=
  (PeriodDomainGeometryGeo_theta V).symm.trans
    (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (ℂ ⊗[ℚ] V)))

/-- The Gram matrix is smooth and its complex directional derivative is a tangent product. -/
theorem PeriodDomainGeometryFA_gram_wirtinger
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hhor : d1_IsHorizontalOn ℂ Φ U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) :
    let N := fun w ↦ (d1b_gram n Q (Φ w))ᵀ
    let A := LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)
      (d1b_tangent Q Φ z)
    ContDiffAt ℝ 2 N z ∧
      fderiv ℝ N z 1 - Complex.I • fderiv ℝ N z Complex.I = (-4 : ℂ) • (N z * A) := by
  classical
  let N := fun w ↦ (d1b_gram n Q (Φ w))ᵀ
  let b := Module.finBasis ℂ (ℂ ⊗[ℚ] V)
  obtain ⟨a, ha⟩ := (hD z hz).1.hodge.exhaustive
  obtain ⟨c, hc⟩ := (hD z hz).1.hodge.separated
  let W := fun w ↦ PeriodDomainGeometryGeo_weilE n Q a c (Φ w)
  let L : (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) →L[ℂ]
      EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →ₗ[ℂ]
      Matrix (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) ℂ :=
    LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ PeriodDomainGeometryGeo_gramL Q j i
  let LC := (LinearMap.toContinuousLinearMap L).restrictScalars ℝ
  have hW : ContDiffAt ℝ 2 W z := by
    unfold W PeriodDomainGeometryGeo_weilE
    exact ContDiffAt.sum fun r _ ↦
      ((PeriodDomainGeometryFA_obl_contDiffAt Φ hhol hD hz r).sub
        (PeriodDomainGeometryFA_obl_contDiffAt Φ hhol hD hz (r + 1))).const_smul _
  have heq : N =ᶠ[𝓝 z] (fun w ↦ LC (W w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hzw := PeriodDomainGeometryGeo_mem_compactDual (hD z hz)
    have hww := PeriodDomainGeometryGeo_mem_compactDual (hD w hw)
    ext i j
    exact PeriodDomainGeometryGeo_gram_eq (hD w hw)
      (PeriodDomainGeometryGeo_eq_top_of_le hzw hww ha le_rfl)
      (PeriodDomainGeometryGeo_eq_bot_of_le hzw hww hc le_rfl) j i
  have hN : ContDiffAt ℝ 2 N z :=
    (LC.contDiff.contDiffAt.comp z hW).congr_of_eventuallyEq heq
  refine ⟨hN, ?_⟩
  ext i j
  let E := (LinearMap.toContinuousLinearMap
    ((LinearMap.proj (R := ℂ) (φ := fun _ : Fin (finrank ℂ (ℂ ⊗[ℚ] V)) ↦ ℂ) j).comp
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (finrank ℂ (ℂ ⊗[ℚ] V)) ↦
        Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ) i) :
      Matrix (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ
  have hd := (E.hasFDerivAt.comp z (hN.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hev (v : ℂ) : fderiv ℝ (fun w ↦ d1b_hodgeForm n Q (Φ w) (b j) (b i)) z v =
      fderiv ℝ N z v i j := by
    change fderiv ℝ (E ∘ N) z v = _
    rw [hd]
    rfl
  change fderiv ℝ N z 1 i j - Complex.I * fderiv ℝ N z Complex.I i j = _
  rw [← hev 1, ← hev Complex.I,
    PeriodDomainGeometryFA_hodgeForm_wirtinger Φ hU hhol hhor hD hz]
  change -4 * d1b_hodgeForm n Q (Φ z) (d1b_tangent Q Φ z (b j)) (b i) =
    -4 * ((N z * LinearMap.toMatrix b b (d1b_tangent Q Φ z)) i j)
  congr 1
  rw [← b.sum_repr (d1b_tangent Q Φ z (b j))]
  simp only [d1b_hodgeForm, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Matrix.mul_apply, LinearMap.toMatrix_apply,
    N, Matrix.transpose_apply, d1b_gram, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- A complex linear combination of real directional derivatives satisfies the product rule. -/
theorem PeriodDomainGeometryFA_directional_mul
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (g h : ℂ → R) (z : ℂ) (ε : ℂ)
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    fderiv ℝ (fun w ↦ g w * h w) z 1 + ε • fderiv ℝ (fun w ↦ g w * h w) z Complex.I =
      (fderiv ℝ g z 1 + ε • fderiv ℝ g z Complex.I) * h z +
      g z * (fderiv ℝ h z 1 + ε • fderiv ℝ h z Complex.I) := by
  rw [fderiv_fun_mul' hg hh]
  change (g z * fderiv ℝ h z 1 + fderiv ℝ g z 1 * h z) +
    ε • (g z * fderiv ℝ h z Complex.I + fderiv ℝ g z Complex.I * h z) = _
  simp only [smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  abel

/-- Differentiating a metric adjoint identity cancels the first metric derivatives. -/
theorem PeriodDomainGeometryFA_differentiated_adjoint
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B N : ℂ → Matrix ι ι ℂ) (z : ℂ)
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z)
    (hN : DifferentiableAt ℝ N z)
    (hHerm : ∀ᶠ w in 𝓝 z, (N w)ᴴ = N w)
    (hAdj : ∀ᶠ w in 𝓝 z, N w * B w = (A w)ᴴ * N w)
    (hNd : fderiv ℝ N z 1 - Complex.I • fderiv ℝ N z Complex.I =
      (-4 : ℂ) • (N z * A z)) :
    N z * (fderiv ℝ B z 1 + Complex.I • fderiv ℝ B z Complex.I) =
      (fderiv ℝ A z 1 - Complex.I • fderiv ℝ A z Complex.I)ᴴ * N z := by
  have hstar (F : ℂ → Matrix ι ι ℂ) (v : ℂ) :
      fderiv ℝ (fun w ↦ (F w)ᴴ) z v = (fderiv ℝ F z v)ᴴ := by
    change fderiv ℝ (fun w ↦ star (F w)) z v = star (fderiv ℝ F z v)
    exact congrArg (fun L : ℂ →L[ℝ] Matrix ι ι ℂ ↦ L v)
      (fderiv_star (𝕜 := ℝ) (F := Matrix ι ι ℂ) (f := F) (x := z))
  have hHerm' : (fun w ↦ (N w)ᴴ) =ᶠ[𝓝 z] N := hHerm
  have hAdj' : (fun w ↦ N w * B w) =ᶠ[𝓝 z] (fun w ↦ (A w)ᴴ * N w) := hAdj
  have hNs (v : ℂ) : (fderiv ℝ N z v)ᴴ = fderiv ℝ N z v := by
    rw [← hstar N v, hHerm'.fderiv_eq]
  have hN0 := hHerm.self_of_nhds
  have hAdj0 := hAdj.self_of_nhds
  have hNbar : fderiv ℝ N z 1 + Complex.I • fderiv ℝ N z Complex.I =
      (-4 : ℂ) • (N z * B z) := by
    calc
      _ = (fderiv ℝ N z 1 - Complex.I • fderiv ℝ N z Complex.I)ᴴ := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hNs,
          show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, sub_neg_eq_add]
      _ = ((-4 : ℂ) • (N z * A z))ᴴ := congrArg Matrix.conjTranspose hNd
      _ = (-4 : ℂ) • (N z * B z) := by
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hN0,
          star_neg, star_ofNat, ← hAdj0]
  have hd := hAdj'.fderiv_eq (𝕜 := ℝ)
  have he :
      (fderiv ℝ N z 1 + Complex.I • fderiv ℝ N z Complex.I) * B z +
        N z * (fderiv ℝ B z 1 + Complex.I • fderiv ℝ B z Complex.I) =
      (fderiv ℝ A z 1 - Complex.I • fderiv ℝ A z Complex.I)ᴴ * N z +
        (A z)ᴴ * (fderiv ℝ N z 1 + Complex.I • fderiv ℝ N z Complex.I) := by
    erw [← PeriodDomainGeometryFA_directional_mul N B z Complex.I hN hB, hd,
      PeriodDomainGeometryFA_directional_mul (fun w ↦ (A w)ᴴ) N z Complex.I hA.star hN,
      hstar A 1, hstar A Complex.I]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, sub_neg_eq_add]
    rfl
  rw [hNbar] at he
  have hc : ((-4 : ℂ) • (N z * B z)) * B z =
      (A z)ᴴ * ((-4 : ℂ) • (N z * B z)) := by
    simp only [smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← hAdj0]
  rw [hc] at he
  exact (add_left_cancel (he.trans (add_comm _ _)))

/-- Reversing the two complex directional derivatives also gives the Laplacian. -/
theorem PeriodDomainGeometryFA_wirtinger_reverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ℂ → E) (z : ℂ) (hP : ContDiffAt ℝ 2 P z) :
    let D := fun w ↦ fderiv ℝ P w 1 + Complex.I • fderiv ℝ P w Complex.I
    fderiv ℝ D z 1 - Complex.I • fderiv ℝ D z Complex.I = Δ P z := by
  have hd := (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd1 := hd.clm_apply (differentiableAt_const (1 : ℂ))
  have hdI := hd.clm_apply (differentiableAt_const Complex.I)
  have hdIs : DifferentiableAt ℝ (fun w ↦ Complex.I • fderiv ℝ P w Complex.I) z :=
    hdI.const_smul Complex.I
  dsimp only
  rw [fderiv_fun_add hd1 hdIs, fderiv_fun_const_smul hdI]
  simp only [add_apply, smul_apply, smul_add, smul_smul, Complex.I_mul_I,
    neg_one_smul, sub_neg_eq_add]
  rw [PeriodDomainGeometryFA_derivative_eval P z 1 1 hP,
    PeriodDomainGeometryFA_derivative_eval P z Complex.I 1 hP,
    PeriodDomainGeometryFA_derivative_eval P z 1 Complex.I hP,
    PeriodDomainGeometryFA_derivative_eval P z Complex.I Complex.I hP]
  have hsym := hP.isSymmSndFDerivAt (by norm_num) (1 : ℂ) Complex.I
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsym]
  module

/-- A commutator differential equation determines the tangent field Laplacian. -/
theorem PeriodDomainGeometryFA_field_laplacian
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (A B : ℂ → R) (z : ℂ) (hA : ContDiffAt ℝ 2 A z)
    (hB : DifferentiableAt ℝ B z)
    (hE : (fun w ↦ fderiv ℝ A w 1 + Complex.I • fderiv ℝ A w Complex.I) =ᶠ[𝓝 z]
      (fun w ↦ (2 : ℂ) • (B w * A w - A w * B w)))
    (hF : fderiv ℝ B z 1 - Complex.I • fderiv ℝ B z Complex.I =
      (2 : ℂ) • (A z * B z - B z * A z)) :
    let D := fderiv ℝ A z 1 - Complex.I • fderiv ℝ A z Complex.I
    let C := A z * B z - B z * A z
    Δ A z = (2 : ℂ) • ((2 : ℂ) • (C * A z - A z * C) + (B z * D - D * B z)) := by
  have hAd := hA.differentiableAt (by norm_num)
  have hBA := hB.mul hAd
  have hAB := hAd.mul hB
  simp only [Pi.mul_def] at hBA hAB
  have hd := hE.fderiv_eq (𝕜 := ℝ)
  rw [← PeriodDomainGeometryFA_wirtinger_reverse A z hA, hd,
    fderiv_fun_const_smul (hBA.fun_sub hAB) (2 : ℂ), fderiv_fun_sub hBA hAB]
  simp only [smul_apply, sub_apply]
  have h₁ := PeriodDomainGeometryFA_directional_mul B A z (-Complex.I) hB hAd
  have h₂ := PeriodDomainGeometryFA_directional_mul A B z (-Complex.I) hAd hB
  simp only [neg_smul, ← sub_eq_add_neg] at h₁ h₂
  have he : ∀ x y u v : R,
      (2 : ℂ) • (x - y) - Complex.I • ((2 : ℂ) • (u - v)) =
      (2 : ℂ) • ((x - Complex.I • u) - (y - Complex.I • v)) := by
    intros
    module
  rw [he, h₁, h₂, hF]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
  module

/-- A complex continuous linear map commutes with complex directional combinations. -/
theorem PeriodDomainGeometryFA_directional_linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) (g : ℂ → E) (z ε : ℂ) (hg : DifferentiableAt ℝ g z) :
    fderiv ℝ (fun w ↦ L (g w)) z 1 + ε • fderiv ℝ (fun w ↦ L (g w)) z Complex.I =
      L (fderiv ℝ g z 1 + ε • fderiv ℝ g z Complex.I) := by
  have hd := ((L.restrictScalars ℝ).hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd
  erw [hd]
  change L (fderiv ℝ g z 1) + ε • L (fderiv ℝ g z Complex.I) = _
  rw [map_add, map_smul]

/-- A positive Gram trace square has real value. -/
theorem PeriodDomainGeometryFA_metric_trace_real
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℂ}
    (hN : N.PosDef) (A : Matrix ι ι ℂ) :
    (((Matrix.trace (N⁻¹ * Aᴴ * N * A)).re : ℝ) : ℂ) =
      Matrix.trace (N⁻¹ * Aᴴ * N * A) := by
  obtain ⟨S, hS, rfl⟩ := PeriodDomainGeometryFA_posDef_factor hN
  rw [PeriodDomainGeometryFA_trace_pairing_normalize S A A hS]
  let T := S * A * S⁻¹
  have hs : star (Matrix.trace (Tᴴ * T)) = Matrix.trace (Tᴴ * T) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im hs
    change -(Matrix.trace (Tᴴ * T)).im = (Matrix.trace (Tᴴ * T)).im at hi
    change 0 = (Matrix.trace (Tᴴ * T)).im
    linarith

/-- The trace speed has no contribution from the commutator in its first derivative. -/
theorem PeriodDomainGeometryFA_trace_first
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℂ → Matrix ι ι ℂ) (z : ℂ)
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z)
    (hF : fderiv ℝ B z 1 - Complex.I • fderiv ℝ B z Complex.I =
      (2 : ℂ) • (A z * B z - B z * A z)) :
    fderiv ℝ (fun w ↦ Matrix.trace (B w * A w)) z 1 -
      Complex.I * fderiv ℝ (fun w ↦ Matrix.trace (B w * A w)) z Complex.I =
      Matrix.trace (B z * (fderiv ℝ A z 1 - Complex.I • fderiv ℝ A z Complex.I)) := by
  let L := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℂ ℂ)
  have h := PeriodDomainGeometryFA_directional_linear L (fun w ↦ B w * A w) z (-Complex.I)
    (hB.mul hA)
  have hm := PeriodDomainGeometryFA_directional_mul B A z (-Complex.I) hB hA
  simp only [neg_smul, ← sub_eq_add_neg] at h hm
  change fderiv ℝ (fun w ↦ L (B w * A w)) z 1 -
    Complex.I • fderiv ℝ (fun w ↦ L (B w * A w)) z Complex.I = _
  erw [h, hm, hF]
  change Matrix.trace (((2 : ℂ) • (A z * B z - B z * A z)) * A z +
    B z * (fderiv ℝ A z 1 - Complex.I • fderiv ℝ A z Complex.I)) = _
  have hc : Matrix.trace ((A z * B z - B z * A z) * A z) = 0 := by
    rw [sub_mul, Matrix.trace_sub, Matrix.trace_mul_cycle (B z) (A z) (A z), sub_self]
  rw [smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, hc, smul_zero, zero_add]

/-- Real conjugation of Euclidean endomorphisms is involutive. -/
theorem PeriodDomainGeometryFA_conjOperator_involutive
    (A : EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) →L[ℂ]
      EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) :
    PeriodDomainGeometryFA_conjOperator (PeriodDomainGeometryFA_conjOperator A) = A := by
  change PeriodDomainGeometryGeo_theta V
      (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm
        (PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_conjMap
          ((PeriodDomainGeometryGeo_theta V).symm A))))) = A
  rw [AlgEquiv.symm_apply_apply]
  apply (PeriodDomainGeometryGeo_theta V).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  apply LinearMap.ext
  intro x
  simp only [PeriodDomainGeometryGeo_conjMap_apply, sigmaQ_involutive]


/-- The gradient square of a real function is the norm square of its complex directional derivative. -/
theorem PeriodDomainGeometryFA_gradient_square
    (s : ℂ → ℝ) (T : ℂ → ℂ) (z : ℂ) (hs : DifferentiableAt ℝ s z)
    (hT : (fun w ↦ (s w : ℂ)) =ᶠ[𝓝 z] T) :
    (fderiv ℝ s z 1) ^ 2 + (fderiv ℝ s z Complex.I) ^ 2 =
      ‖fderiv ℝ T z 1 - Complex.I * fderiv ℝ T z Complex.I‖ ^ 2 := by
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp z hs.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd
  have hv (v : ℂ) : fderiv ℝ T z v = (fderiv ℝ s z v : ℂ) := by
    rw [← hT.fderiv_eq]
    erw [hd]
    rfl
  rw [hv 1, hv Complex.I, Complex.sq_norm]
  simp [Complex.normSq, pow_two]

/-- A positive Gram trace norm is nonnegative. -/
theorem PeriodDomainGeometryFA_metric_trace_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℂ}
    (hN : N.PosDef) (A : Matrix ι ι ℂ) :
    0 ≤ (Matrix.trace (N⁻¹ * Aᴴ * N * A)).re := by
  obtain ⟨S, hS, rfl⟩ := PeriodDomainGeometryFA_posDef_factor hN
  rw [PeriodDomainGeometryFA_trace_norm_normalize S A hS]
  exact (RCLike.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self (S * A * S⁻¹)).trace_nonneg).1

/-- Real conjugation preserves composition of Euclidean endomorphisms. -/
theorem PeriodDomainGeometryFA_conjOperator_mul
    (A B : EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) →L[ℂ]
      EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) :
    PeriodDomainGeometryFA_conjOperator (A * B) =
      PeriodDomainGeometryFA_conjOperator A * PeriodDomainGeometryFA_conjOperator B := by
  change PeriodDomainGeometryGeo_theta V
      (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm (A * B))) =
    PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm A)) *
      PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm B))
  erw [(PeriodDomainGeometryGeo_theta V).symm.map_mul, ← (PeriodDomainGeometryGeo_theta V).map_mul]
  apply congrArg (PeriodDomainGeometryGeo_theta V)
  apply LinearMap.ext
  intro x
  change sigmaQ V (((PeriodDomainGeometryGeo_theta V).symm A)
      (((PeriodDomainGeometryGeo_theta V).symm B) (sigmaQ V x))) =
    sigmaQ V (((PeriodDomainGeometryGeo_theta V).symm A)
      (sigmaQ V (sigmaQ V (((PeriodDomainGeometryGeo_theta V).symm B) (sigmaQ V x)))))
  rw [sigmaQ_involutive]

/-- The trace speed Hessian separates the tangent derivative norm and commutator square. -/
theorem PeriodDomainGeometryFA_trace_hessian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℂ → Matrix ι ι ℂ) (z : ℂ)
    (hA : ContDiffAt ℝ 2 A z) (hB : ContDiffAt ℝ 2 B z)
    (hE : (fun w ↦ fderiv ℝ A w 1 + Complex.I • fderiv ℝ A w Complex.I) =ᶠ[𝓝 z]
      (fun w ↦ (2 : ℂ) • (B w * A w - A w * B w)))
    (hF : (fun w ↦ fderiv ℝ B w 1 - Complex.I • fderiv ℝ B w Complex.I) =ᶠ[𝓝 z]
      (fun w ↦ (2 : ℂ) • (A w * B w - B w * A w))) :
    let D := fderiv ℝ A z 1 - Complex.I • fderiv ℝ A z Complex.I
    let E := fderiv ℝ B z 1 + Complex.I • fderiv ℝ B z Complex.I
    let C := A z * B z - B z * A z
    Δ (fun w ↦ Matrix.trace (B w * A w)) z =
      Matrix.trace (E * D) + 4 * Matrix.trace (C * C) := by
  let T := fun w ↦ Matrix.trace (B w * A w)
  let D := fun w ↦ fderiv ℝ A w 1 - Complex.I • fderiv ℝ A w Complex.I
  let L := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℂ ℂ)
  have hT : ContDiffAt ℝ 2 T z :=
    (L.restrictScalars ℝ).contDiff.contDiffAt.comp z (hB.mul hA)
  have hD : DifferentiableAt ℝ D z := by
    have hd := (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (hd.clm_apply (differentiableAt_const _)).sub
      ((hd.clm_apply (differentiableAt_const _)).const_smul Complex.I)
  have heq : (fun w ↦ fderiv ℝ T w 1 - Complex.I • fderiv ℝ T w Complex.I) =ᶠ[𝓝 z]
      (fun w ↦ L (B w * D w)) := by
    filter_upwards [hA.eventually (by norm_num), hB.eventually (by norm_num), hF] with w hwA hwB hwF
    exact PeriodDomainGeometryFA_trace_first A B w (hwA.differentiableAt (by norm_num))
      (hwB.differentiableAt (by norm_num)) hwF
  dsimp only
  change Δ T z = _
  erw [← PeriodDomainGeometryFA_wirtinger_mixed T z hT, heq.fderiv_eq,
    PeriodDomainGeometryFA_directional_linear L (fun w ↦ B w * D w) z Complex.I
      ((hB.differentiableAt (by norm_num)).mul hD),
    PeriodDomainGeometryFA_directional_mul B D z Complex.I
      (hB.differentiableAt (by norm_num)) hD,
    PeriodDomainGeometryFA_wirtinger_mixed A z hA,
    PeriodDomainGeometryFA_field_laplacian A B z hA
      (hB.differentiableAt (by norm_num)) hE hF.self_of_nhds]
  change Matrix.trace (_ + _) = _
  rw [Matrix.trace_add, mul_smul_comm, Matrix.trace_smul, mul_add, Matrix.trace_add,
    mul_smul_comm, Matrix.trace_smul, PeriodDomainGeometryFA_trace_nested_commutator]
  have hc : Matrix.trace (B z * (B z * D z - D z * B z)) = 0 := by
    simp only [mul_sub, Matrix.trace_sub, ← mul_assoc]
    rw [Matrix.trace_mul_cycle (B z) (D z) (B z), sub_self]
  erw [hc]
  simp only [smul_eq_mul, add_zero]
  dsimp only [D]
  ring
  exact add_comm _ _

set_option maxHeartbeats 400000 in
/-- The tangent and its real conjugate satisfy the matrix commutator differential equations. -/
theorem PeriodDomainGeometryFA_matrix_tangent_equations
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hhor : d1_IsHorizontalOn ℂ Φ U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) :
    let e := LinearMap.toMatrix (Module.finBasis ℂ (ℂ ⊗[ℚ] V)) (Module.finBasis ℂ _)
    let A := fun w ↦ e (d1b_tangent Q Φ w)
    let B := fun w ↦ e (PeriodDomainGeometryGeo_conjMap (d1b_tangent Q Φ w))
    ContDiffAt ℝ 2 A z ∧ ContDiffAt ℝ 2 B z ∧
      fderiv ℝ A z 1 + Complex.I • fderiv ℝ A z Complex.I = (2 : ℂ) • (B z * A z - A z * B z) ∧
      fderiv ℝ B z 1 - Complex.I • fderiv ℝ B z Complex.I = (2 : ℂ) • (A z * B z - B z * A z) := by
  let A := fun w ↦ PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w)
  let C := PeriodDomainGeometryFA_conjOperator (V := V)
  let M := LinearMap.toContinuousLinearMap (PeriodDomainGeometryFA_matrixOperator (V := V)).toLinearMap
  have hA : ContDiffAt ℝ 2 A z := PeriodDomainGeometryFA_tangent_contDiffAt Φ hU hhol hhor hD hz
  have hB : ContDiffAt ℝ 2 (fun w ↦ C (A w)) z := C.contDiff.contDiffAt.comp z hA
  have hCA (w : ℂ) : C (A w) =
      PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_conjMap (d1b_tangent Q Φ w)) := by
    change PeriodDomainGeometryGeo_theta V
      (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm
        (PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w)))) = _
    rw [AlgEquiv.symm_apply_apply]
  have hE : fderiv ℝ A z 1 + Complex.I • fderiv ℝ A z Complex.I =
      (2 : ℂ) • (C (A z) * A z - A z * C (A z)) := by
    have h := PeriodDomainGeometryFA_tangent_commutator_equation Φ hU hhol hhor hD hz
    rw [hCA]
    exact h
  have hCd (v : ℂ) : fderiv ℝ (fun w ↦ C (A w)) z v = C (fderiv ℝ A z v) := by
    have h := (C.hasFDerivAt.comp z (hA.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    simp only [Function.comp_def] at h
    rw [h]
    rfl
  have hF : fderiv ℝ (fun w ↦ C (A w)) z 1 -
      Complex.I • fderiv ℝ (fun w ↦ C (A w)) z Complex.I =
      (2 : ℂ) • (A z * C (A z) - C (A z) * A z) := by
    rw [hCd, hCd]
    have he : C (fderiv ℝ A z 1 + Complex.I • fderiv ℝ A z Complex.I) =
        C (fderiv ℝ A z 1) - Complex.I • C (fderiv ℝ A z Complex.I) := by
      rw [map_add, PeriodDomainGeometryFA_conjOperator_smul]
      simp only [show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, sub_eq_add_neg]
      rfl
    rw [← he, hE, PeriodDomainGeometryFA_conjOperator_smul, map_sub,
      PeriodDomainGeometryFA_conjOperator_mul, PeriodDomainGeometryFA_conjOperator_mul,
      PeriodDomainGeometryFA_conjOperator_involutive]
    norm_num
    rfl
  have hMA (w : ℂ) : M (A w) =
      LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _) (d1b_tangent Q Φ w) := by
    change LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)
      ((PeriodDomainGeometryGeo_theta V).symm (PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ w))) = _
    rw [AlgEquiv.symm_apply_apply]
  have hMB (w : ℂ) : M (C (A w)) =
      LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)
        (PeriodDomainGeometryGeo_conjMap (d1b_tangent Q Φ w)) := by
    rw [hCA]
    change LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)
      ((PeriodDomainGeometryGeo_theta V).symm (PeriodDomainGeometryGeo_theta V
        (PeriodDomainGeometryGeo_conjMap (d1b_tangent Q Φ w)))) = _
    rw [AlgEquiv.symm_apply_apply]
  dsimp only
  simp_rw [← hMA, ← hMB]
  refine ⟨(M.restrictScalars ℝ).contDiff.contDiffAt.comp z hA,
    (M.restrictScalars ℝ).contDiff.contDiffAt.comp z hB, ?_, ?_⟩
  · change fderiv ℝ (fun w ↦ M (A w)) z 1 +
      Complex.I • fderiv ℝ (fun w ↦ M (A w)) z Complex.I = _
    refine (PeriodDomainGeometryFA_directional_linear M A z Complex.I
      (hA.differentiableAt (by norm_num))).trans ?_
    rw [hE]
    change PeriodDomainGeometryFA_matrixOperator ((2 : ℂ) • (C (A z) * A z - A z * C (A z))) = _
    simp only [map_smul, map_sub, map_mul]
    rfl
  · change fderiv ℝ (fun w ↦ M (C (A w))) z 1 -
      Complex.I • fderiv ℝ (fun w ↦ M (C (A w))) z Complex.I = _
    have h := PeriodDomainGeometryFA_directional_linear M (fun w ↦ C (A w)) z (-Complex.I)
      (hB.differentiableAt (by norm_num))
    simp only [neg_smul, ← sub_eq_add_neg] at h
    refine h.trans ?_
    rw [hF]
    change PeriodDomainGeometryFA_matrixOperator ((2 : ℂ) • (A z * C (A z) - C (A z) * A z)) = _
    simp only [map_smul, map_sub, map_mul]
    rfl

/-- The matrix commutator equations imply the real speed Hessian estimate. -/
theorem PeriodDomainGeometryFA_matrix_speed_hessian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B N : ℂ → Matrix ι ι ℂ) (z : ℂ)
    (hA : ContDiffAt ℝ 2 A z) (hB : ContDiffAt ℝ 2 B z)
    (hN : DifferentiableAt ℝ N z)
    (hPos : ∀ᶠ w in 𝓝 z, (N w).PosDef)
    (hAdj : ∀ᶠ w in 𝓝 z, B w = (N w)⁻¹ * (A w)ᴴ * N w)
    (hNd : fderiv ℝ N z 1 - Complex.I • fderiv ℝ N z Complex.I =
      (-4 : ℂ) • (N z * A z))
    (hE : (fun w ↦ fderiv ℝ A w 1 + Complex.I • fderiv ℝ A w Complex.I) =ᶠ[𝓝 z]
      (fun w ↦ (2 : ℂ) • (B w * A w - A w * B w)))
    (hF : (fun w ↦ fderiv ℝ B w 1 - Complex.I • fderiv ℝ B w Complex.I) =ᶠ[𝓝 z]
      (fun w ↦ (2 : ℂ) • (A w * B w - B w * A w)))
    (hpos : 0 < (Matrix.trace (B z * A z)).re) :
    let s := fun w ↦ (Matrix.trace (B w * A w)).re
    let C := A z * B z - B z * A z
    (Matrix.trace (C * C)).re * s z +
      ((fderiv ℝ s z 1) ^ 2 + (fderiv ℝ s z Complex.I) ^ 2) ≤ s z * Δ s z := by
  let T := fun w ↦ Matrix.trace (B w * A w)
  let s := fun w ↦ (T w).re
  let D := fderiv ℝ A z 1 - Complex.I • fderiv ℝ A z Complex.I
  let E := fderiv ℝ B z 1 + Complex.I • fderiv ℝ B z Complex.I
  let C := A z * B z - B z * A z
  let L := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℂ ℂ)
  have hT : ContDiffAt ℝ 2 T z :=
    (L.restrictScalars ℝ).contDiff.contDiffAt.comp z (hB.mul hA)
  have hs : ContDiffAt ℝ 2 s z := Complex.reCLM.contDiff.contDiffAt.comp z hT
  have hP0 := hPos.self_of_nhds
  have hB0 := hAdj.self_of_nhds
  have hRel : ∀ᶠ w in 𝓝 z, N w * B w = (A w)ᴴ * N w := by
    filter_upwards [hPos, hAdj] with w hw hwB
    have hd := (Matrix.isUnit_iff_isUnit_det (N w)).mp hw.isUnit
    rw [hwB, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ hd, one_mul]
  have hDE : N z * E = Dᴴ * N z := PeriodDomainGeometryFA_differentiated_adjoint A B N z
    (hA.differentiableAt (by norm_num)) (hB.differentiableAt (by norm_num)) hN
    (hPos.mono fun w hw ↦ hw.isHermitian.eq) hRel hNd
  have hDadj : E = (N z)⁻¹ * Dᴴ * N z := by
    have hd := (Matrix.isUnit_iff_isUnit_det (N z)).mp hP0.isUnit
    calc
      E = (N z)⁻¹ * (N z * E) := (Matrix.nonsing_inv_mul_cancel_left (N z) E hd).symm
      _ = (N z)⁻¹ * Dᴴ * N z := by rw [hDE, mul_assoc]
  have hCS := PeriodDomainGeometryFA_metric_trace_cauchy_schwarz hP0 (A z) D
  rw [← hB0, ← hDadj] at hCS
  have hCadj : (N z)⁻¹ * Cᴴ * N z = C := by
    simpa only [C, hB0] using PeriodDomainGeometryFA_metric_commutator_selfadjoint hP0 (A z)
  have hk := PeriodDomainGeometryFA_metric_trace_nonneg hP0 C
  rw [hCadj] at hk
  have hreal : (fun w ↦ (s w : ℂ)) =ᶠ[𝓝 z] T := by
    filter_upwards [hPos, hAdj] with w hw hwB
    change ((Matrix.trace (B w * A w)).re : ℂ) = Matrix.trace (B w * A w)
    rw [hwB]
    exact PeriodDomainGeometryFA_metric_trace_real hw (A w)
  have hg := PeriodDomainGeometryFA_gradient_square s T z (hs.differentiableAt (by norm_num)) hreal
  rw [PeriodDomainGeometryFA_trace_first A B z (hA.differentiableAt (by norm_num))
    (hB.differentiableAt (by norm_num)) hF.self_of_nhds] at hg
  have hl : Δ s z = (Matrix.trace (E * D)).re + 4 * (Matrix.trace (C * C)).re := by
    have hr := hT.laplacian_CLM_comp_left (l := Complex.reCLM)
    change Δ s z = (Δ T z).re at hr
    rw [hr, PeriodDomainGeometryFA_trace_hessian A B z hA hB hE hF]
    norm_num [D, E, C, Complex.add_re, Complex.mul_re]
  change (Matrix.trace (C * C)).re * s z + _ ≤ s z * Δ s z
  rw [hg, hl]
  change ‖Matrix.trace (B z * D)‖ ^ 2 ≤ s z * (Matrix.trace (E * D)).re at hCS
  have hp : 0 ≤ (Matrix.trace (C * C)).re * s z := mul_nonneg hk hpos.le
  nlinarith
/-- The local differential estimate before the uniform algebraic commutator bound.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; Carlson--Müller-Stach--Peters,
Period Mappings and Period Domains, second edition, §13.1. -/
theorem PeriodDomainGeometryAst_log_speed_commutator
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hhor : d1_IsHorizontalOn ℂ Φ U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U)
    (hpos : 0 < d1b_speedSq n Q Φ z) :
    d1b_gsNormSq n Q (Φ z)
        (PeriodDomainGeometryAst_commutator n Q (Φ z) (d1b_tangent Q Φ z)) /
      d1b_speedSq n Q Φ z ≤ Δ (fun w ↦ Real.log (d1b_speedSq n Q Φ w)) z := by
  classical
  apply (PeriodDomainGeometryFA_log_speed_iff Φ hU hhol hD hz hpos).2
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (ℂ ⊗[ℚ] V))
  let A := fun w ↦ e (d1b_tangent Q Φ w)
  let B := fun w ↦ e (PeriodDomainGeometryGeo_conjMap (d1b_tangent Q Φ w))
  let N := fun w ↦ (d1b_gram n Q (Φ w))ᵀ
  let s := fun w ↦ (Matrix.trace (B w * A w)).re
  let C := A z * B z - B z * A z
  have hX (w : ℂ) (hw : w ∈ U) :=
    (PeriodDomainGeometryGeo_horizontal_iff_tangent Φ hU hhol hD).mp hhor w hw
  have hdata (w : ℂ) (hw : w ∈ U) :=
    PeriodDomainGeometryFA_matrix_tangent_equations Φ hU hhol hhor hD hw
  have hAdj (w : ℂ) (hw : w ∈ U) : B w = (N w)⁻¹ * (A w)ᴴ * N w := by
    have h := congrArg e (PeriodDomainGeometryFA_horizontal_adjoint (hD w hw) (hX w hw))
    change e ((LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)).symm
      ((N w)⁻¹ * (A w)ᴴ * N w)) = B w at h
    change (LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _))
      ((LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)).symm
        ((N w)⁻¹ * (A w)ᴴ * N w)) = B w at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hPos : ∀ᶠ w in 𝓝 z, (N w).PosDef := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (PeriodDomainGeometryFA_gram_posDef (hD w hw)).transpose
  have hAdj' : ∀ᶠ w in 𝓝 z, B w = (N w)⁻¹ * (A w)ᴴ * N w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hAdj w hw
  have hE : (fun w ↦ fderiv ℝ A w 1 + Complex.I • fderiv ℝ A w Complex.I) =ᶠ[𝓝 z]
      (fun w ↦ (2 : ℂ) • (B w * A w - A w * B w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (hdata w hw).2.2.1
  have hF : (fun w ↦ fderiv ℝ B w 1 - Complex.I • fderiv ℝ B w Complex.I) =ᶠ[𝓝 z]
      (fun w ↦ (2 : ℂ) • (A w * B w - B w * A w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (hdata w hw).2.2.2
  have heq : d1b_speedSq n Q Φ =ᶠ[𝓝 z] s := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact PeriodDomainGeometryFA_horizontal_norm_trace (hD w hw) (hX w hw)
  have hGram := PeriodDomainGeometryFA_gram_wirtinger Φ hU hhol hhor hD hz
  have hpos' : 0 < s z := by rw [← heq.self_of_nhds]; exact hpos
  have hineq := PeriodDomainGeometryFA_matrix_speed_hessian A B N z
    (hdata z hz).1 (hdata z hz).2.1 (hGram.1.differentiableAt (by norm_num))
    hPos hAdj' hGram.2 hE hF hpos'
  have hcomm : d1b_gsNormSq n Q (Φ z)
      (PeriodDomainGeometryAst_commutator n Q (Φ z) (d1b_tangent Q Φ z)) =
      (Matrix.trace (C * C)).re := by
    rw [PeriodDomainGeometryFA_commutator_norm_trace (hD z hz)]
    change (Matrix.trace (e (PeriodDomainGeometryAst_commutator n Q (Φ z) (d1b_tangent Q Φ z)) *
      e (PeriodDomainGeometryAst_commutator n Q (Φ z) (d1b_tangent Q Φ z)))).re = _
    simp only [PeriodDomainGeometryAst_commutator, map_sub, map_mul,
      PeriodDomainGeometryFA_horizontal_adjoint (hD z hz) (hX z hz)]
    rfl
  rw [hcomm, heq.self_of_nhds, heq.fderiv_eq,
    (InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds]
  exact hineq

end HodgeLean.Foundations.Program
