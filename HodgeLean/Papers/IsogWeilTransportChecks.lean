module

public import HodgeLean.Papers.IsogWeilTransport
public import HodgeLean.Papers.G34Assembly
public import HodgeLean.Papers.G32FamilyDefs
public import HodgeLean.Foundations.Program.CompensationEightfold
public import HodgeLean.Foundations.Program.UniversalFamilyCover
public import HodgeLean.Foundations.Program.G34Native.BoundaryUniversalFamily
public import HodgeLean.Papers.WeilTransfer
import HodgeLean.Foundations.Program.UniversalFamilyB60cIsogeny

@[expose] public section

noncomputable section

set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Set
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations

namespace HodgeLean.Papers

/-- Supply transport to the G34 assembly theorem. -/
theorem g34a_theoremA_using_isog_transport (F : wtr_UniversalFamily 4 1) (P : g34h_PrymFamily)
    (h46 : g34s_Prop46 P) (Φ : g34b_BoundaryPeriodMap F P.fiber)
    (hpar : ∀ s, g34b_ParabolicPolarization (g34h_fiber_polarized P s))
    (spread : ∃ C : Set (Set (wtr_Domain 4)), C.Countable ∧
      (∀ Z ∈ C, IsClosedAnalytic (Fin (4 ^ 2) → ℂ) Z) ∧ {m | wtr_WeilAlg (F.univ m)} = ⋃₀ C)
    (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] :
    G34TheoremAStatement A :=
  g34a_theoremA F P h46 Φ hpar spread (transport := wtr_weilAlg_iff_of_KIsog) A

/-- Supply transport to the G34 boundary theorem. -/
theorem g34b_theoremA_of_boundary_using_isog_transport (F : wtr_UniversalFamily 4 1) {S : Type}
    (fiber : S → wtr_Variety 4) (fiber_polarized : ∀ s, wtr_PolarizedWeil 4 (fiber s))
    (hpar : ∀ s, g34b_ParabolicPolarization (fiber_polarized s))
    (Φ : g34b_BoundaryPeriodMap F fiber) (fiber_alg : ∀ s, wtr_WeilAlg (fiber s))
    (spread : ∃ C : Set (Set (wtr_Domain 4)), C.Countable ∧
      (∀ Z ∈ C, IsClosedAnalytic (Fin (4 ^ 2) → ℂ) Z) ∧ {m | wtr_WeilAlg (F.univ m)} = ⋃₀ C)
    (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] :
    G34TheoremAStatement A :=
  g34b_theoremA_of_boundary F fiber fiber_polarized hpar Φ fiber_alg spread
    (transport := wtr_weilAlg_iff_of_KIsog) A

/-- Supply the transport field of the G32 family record. -/
theorem g32h_remainingFields_using_isog_transport (F : g32m_UniversalFamily)
    (P : g32h_PrymFamily)
    (fiber_disc : ∀ s (h : g32t_PolarizedWeil (P.fiber s)), g32t_disc h = classNegTwo)
    (fiber_alg : ∀ s, g32t_WeilAlg (P.fiber s))
    (dominant : ∃ U : Set g32m_Domain, IsOpen U ∧ U.Nonempty ∧
      ∀ m ∈ U, ∃ s, g32t_KIsog (P.fiber s) (F.univ m))
    (spread : ∃ C : Set (Set g32m_Domain), C.Countable ∧
      (∀ Z ∈ C, IsClosedAnalytic (Fin 9 → ℂ) Z) ∧ {m | g32t_WeilAlg (F.univ m)} = ⋃₀ C) :
    Nonempty (g32h_RemainingFields F P) :=
  ⟨g32h_RemainingFields.mk fiber_disc fiber_alg dominant spread
    (transport := g32t_weilAlg_iff_of_KIsog)⟩

open IsogWeilTransportDefs HodgeLean.Foundations.Program

/-- Definition 2.1 evaluates the holomorphic eigenspace dimension on a polarized sixfold. -/
theorem wtr_sixfold_weilCodim_eq_three (P : g32t_Sixfold) (hP : wtr_PolarizedWeil 3 P) :
    weilCodim P = 3 := by
  have h := two_mul_finrank_vs_inf_h10_eq (finiteBetti_abelian P.X)
    (spec_bettiDeRhamIso_abelian P.X) (hodgeDecomposition_of_abelian P.X)
    (torusCohomology_cupProductOf P.X) (by norm_num : (0 : ℚ) < 3) P.W hP.isWeilType
  change 2 * weilCodim P = _ at h
  rw [hP.dim_eq] at h
  omega

/-- The rational Weil plane has a nonzero member by its rank computation. -/
theorem wtr_sixfold_weilPlane_exists_ne_zero (P : g32t_Sixfold) (hP : wtr_PolarizedWeil 3 P) :
    ∃ x ∈ weilPlane P hP.isWeilType, x ≠ 0 := by
  have hdim : 0 < dim P.X.left := by rw [hP.dim_eq]; decide
  have hr := HodgeLean.Foundations.Program.cq8_weilClassOf_finrank (finiteBetti_abelian P.X)
    (spec_bettiDeRhamIso_abelian P.X) (hodgeDecomposition_of_abelian P.X)
    (torusCohomology_cupProductOf P.X) (by norm_num : (0 : ℚ) < 3) P.W hP.isWeilType hdim
  change Module.finrank ℚ ↥(weilPlane P hP.isWeilType) = 2 at hr
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro h
  rw [h, finrank_bot] at hr
  norm_num at hr

private theorem constantPull_eq_zero (P : g32t_Sixfold) (hP : wtr_PolarizedWeil 3 P) :
    homPullback (1 : P.X ⟶ P.X) (2 * weilCodim P) = 0 := by
  have h := spec_homPullback_zpow_degree (1 : P.X ⟶ P.X) 0 (2 * weilCodim P)
  have hn : 2 * weilCodim P ≠ 0 := by rw [wtr_sixfold_weilCodim_eq_three P hP]; decide
  rw [zpow_zero, Int.cast_zero, zero_pow hn, zero_smul] at h
  exact h

/-- The degree-six pullback factor separates multiplication by two from zero and identity. -/
theorem wtr_sixfold_double_pullback (P : g32t_Sixfold) (hP : wtr_PolarizedWeil 3 P) :
    ∃ x ∈ weilPlane P hP.isWeilType, x ≠ 0 ∧
      homPullback (𝟙 P.X ^ (2 : ℤ)) (2 * weilCodim P) x = (64 : ℚ) • x ∧
      homPullback (1 : P.X ⟶ P.X) (2 * weilCodim P) x ≠ (64 : ℚ) • x ∧
      homPullback (𝟙 P.X) (2 * weilCodim P) x ≠ (64 : ℚ) • x := by
  obtain ⟨x, hx, hnz⟩ := wtr_sixfold_weilPlane_exists_ne_zero P hP
  refine ⟨x, hx, hnz, ?_, ?_, ?_⟩
  · rw [spec_homPullback_zpow_degree, spec_homPullback_id, LinearMap.smul_apply,
      LinearMap.id_apply]
    have hscale : ((2 : ℤ) : ℚ) ^ (2 * weilCodim P) = 64 := by
      rw [wtr_sixfold_weilCodim_eq_three P hP]
      norm_num
    rw [hscale]
  · rw [constantPull_eq_zero P hP, LinearMap.zero_apply]
    exact Ne.symm (smul_ne_zero (by norm_num : (64 : ℚ) ≠ 0) hnz)
  · rw [spec_homPullback_id, LinearMap.id_apply]
    intro h
    have hz : (63 : ℚ) • x = 0 := by
      calc
        _ = ((64 : ℚ) - 1) • x := by norm_num
        _ = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    exact (smul_ne_zero (by norm_num : (63 : ℚ) ≠ 0) hnz) hz

/-- Even with the self-comparison degree cast, constant pullback loses the Weil plane. -/
theorem wtr_sixfold_constant_plane_image_ne (P : g32t_Sixfold) (hP : wtr_PolarizedWeil 3 P)
    (h : weilCodim P = weilCodim P) :
    ((weilPlane P hP.isWeilType).map
      (HQ.castEquiv P.X (congrArg (fun k : ℕ => 2 * k) h)).toLinearMap).map
        (homPullback (1 : P.X ⟶ P.X) (2 * weilCodim P)) ≠ weilPlane P hP.isWeilType := by
  obtain ⟨x, hx, hnz⟩ := wtr_sixfold_weilPlane_exists_ne_zero P hP
  rw [constantPull_eq_zero P hP]
  intro he
  rw [← he] at hx
  obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hx
  exact hnz (hy.symm.trans (LinearMap.zero_apply y))

/-- Apply the scoped plane comparison to the degree-six plane on polarized sixfolds. -/
theorem wtr_sixfold_transport_plane (P Q : wtr_Variety 3) (f : P.X ⟶ Q.X)
    [IsMonHom f] (hf : ccm2_IsogenyOnPoints f)
    (hJ : letI := (torusCohomology_cupProductOf P.X).finite
      letI := (torusCohomology_cupProductOf Q.X).finite
      ∀ x, homPullback f 1 (Q.W.J x) = P.W.J (homPullback f 1 x))
    (hP : wtr_PolarizedWeil 3 P) (hQ : wtr_PolarizedWeil 3 Q) :
    ((weilPlane Q hQ.isWeilType).map
      (HQ.castEquiv Q.X (congrArg (fun k : ℕ => 2 * k)
        ((wtr_sixfold_weilCodim_eq_three Q hQ).trans
          (wtr_sixfold_weilCodim_eq_three P hP).symm))).toLinearMap).map
        (homPullback f (2 * weilCodim P)) = weilPlane P hP.isWeilType := by
  obtain ⟨_, hPlane⟩ := wtr_weilPlane_pullback_paper (n := 3) (by decide) f hf hJ hP hQ
  exact hPlane

/-- The holomorphic √−3 eigenspace at the explicit origin has dimension three. -/
theorem wtr_universal_origin_hodge_dimension :
    g32h_h10 (b60b_univ ⟨0, g32m_zero_mem⟩) = 3 :=
  (b60b_signature ⟨0, g32m_zero_mem⟩).1

#print axioms wtr_universal_origin_hodge_dimension

private theorem sixfold_double_package (P : g32t_Sixfold) (hP : wtr_PolarizedWeil 3 P) :
    ∃ hP : wtr_PolarizedWeil 3 P,
      weilCodim P = 3 ∧
      ∃ x ∈ weilPlane P hP.isWeilType, x ≠ 0 ∧
        homPullback (𝟙 P.X ^ (2 : ℤ)) (2 * weilCodim P) x = (64 : ℚ) • x ∧
        homPullback (1 : P.X ⟶ P.X) (2 * weilCodim P) x ≠ (64 : ℚ) • x ∧
        homPullback (𝟙 P.X) (2 * weilCodim P) x ≠ (64 : ℚ) • x :=
  ⟨hP, wtr_sixfold_weilCodim_eq_three P hP, wtr_sixfold_double_pullback P hP⟩

set_option maxHeartbeats 400000 in
/-- The actual universal sixfold at the origin has a nonzero class scaled by 64. -/
theorem wtr_universal_origin_double_pullback :
    let P := b60b_univ ⟨0, g32m_zero_mem⟩
    ∃ hP : wtr_PolarizedWeil 3 P,
      weilCodim P = 3 ∧
      ∃ x ∈ weilPlane P hP.isWeilType, x ≠ 0 ∧
        homPullback (𝟙 P.X ^ (2 : ℤ)) (2 * weilCodim P) x = (64 : ℚ) • x ∧
        homPullback (1 : P.X ⟶ P.X) (2 * weilCodim P) x ≠ (64 : ℚ) • x ∧
        homPullback (𝟙 P.X) (2 * weilCodim P) x ≠ (64 : ℚ) • x := by
  obtain ⟨hP, _⟩ :=
    (g32t_isMember_iff (b60b_univ ⟨0, g32m_zero_mem⟩)).mp (b60b_member ⟨0, g32m_zero_mem⟩)
  exact sixfold_double_package (b60b_univ ⟨0, g32m_zero_mem⟩)
    ((wtr_polarizedWeil_three_iff (b60b_univ ⟨0, g32m_zero_mem⟩)).mpr hP)

example : weilCodim (b60b_univ ⟨0, g32m_zero_mem⟩) = 3 := by
  exact wtr_universal_origin_hodge_dimension

example :
    let P := b60b_univ ⟨0, g32m_zero_mem⟩
    ∃ hP : wtr_PolarizedWeil 3 P, ∃ x ∈ weilPlane P hP.isWeilType, x ≠ 0 := by
  obtain ⟨hP, _, x, hx, hnz, _, _, _⟩ := wtr_universal_origin_double_pullback
  exact ⟨hP, x, hx, hnz⟩

private theorem nonzero_action_and_polarization (P : g32t_Sixfold)
    (hP : wtr_PolarizedWeil 3 P) :
    letI := (torusCohomology_cupProductOf P.X).finite
    P.W.J ≠ 0 ∧ P.pol ≠ 0 := by
  let T := torusCohomology_cupProductOf P.X
  letI := T.finite
  have hf : 0 < Module.finrank ℚ (HQ P.X 1) := by
    rw [T.finrank_eq, hP.dim_eq]
    decide
  letI := Module.nontrivial_of_finrank_pos hf
  obtain ⟨x, hx⟩ := exists_ne (0 : HQ P.X 1)
  constructor
  · intro hJ
    have hs := LinearMap.congr_fun P.W.J_sq x
    simp only [hJ, LinearMap.comp_apply, LinearMap.zero_apply,
      LinearMap.smul_apply, LinearMap.id_apply] at hs
    exact (smul_ne_zero (by norm_num : -(3 : ℚ) ≠ 0) hx) hs.symm
  · intro hpol
    have hs := hP.nondegenerate.2
    obtain ⟨φ, hφ⟩ := hs x
    have hz : polarizationVec T P.pol = 0 := by rw [hpol, polarizationVec, map_zero]
    rw [hz, map_zero, LinearMap.zero_apply] at hφ
    exact hx hφ.symm

/-- Both algebraicity interfaces compare an actual source to the universal fibre selected by cover. -/
theorem wtr_universal_origin_algebraicity_transport :
    let P := b60b_univ ⟨0, g32m_zero_mem⟩
    letI := (torusCohomology_cupProductOf P.X).finite
    0 < dim P.X.left ∧ P.W.J ≠ 0 ∧ P.pol ≠ 0 ∧
      ∃ τ : g32m_Domain, let Q := b60b_univ τ
        letI := (torusCohomology_cupProductOf Q.X).finite
        0 < dim Q.X.left ∧ Q.W.J ≠ 0 ∧ Q.pol ≠ 0 ∧ wtr_KIsog (n := 3) P Q ∧
        (g32t_WeilAlg P → g32t_WeilAlg Q) ∧
        (wtr_WeilAlg (n := 3) Q → wtr_WeilAlg (n := 3) P) := by
  let τ₀ : g32m_Domain := ⟨0, g32m_zero_mem⟩
  let P := b60b_univ τ₀
  obtain ⟨hP', _⟩ := (g32t_isMember_iff P).mp (b60b_member τ₀)
  have hP := (wtr_polarizedWeil_three_iff P).mpr hP'
  obtain ⟨τ, hisog⟩ := b60c_cover P (b60b_member τ₀)
  let Q := b60b_univ τ
  obtain ⟨hQ', _⟩ := (g32t_isMember_iff Q).mp (b60b_member τ)
  have hQ := (wtr_polarizedWeil_three_iff Q).mpr hQ'
  obtain ⟨hJP, hpP⟩ := nonzero_action_and_polarization P hP
  obtain ⟨hJQ, hpQ⟩ := nonzero_action_and_polarization Q hQ
  have hdimP : 0 < dim P.X.left := by rw [hP.dim_eq]; decide
  have hdimQ : 0 < dim Q.X.left := by rw [hQ.dim_eq]; decide
  exact ⟨hdimP, hJP, hpP, τ, hdimQ, hJQ, hpQ, hisog,
    (g32t_weilAlg_iff_of_KIsog P Q hisog).mp,
    (wtr_weilAlg_iff_of_KIsog_paper (n := 3) (by decide) P Q hP hQ hisog).mpr⟩

private theorem double_pullback_one (P : g32t_Sixfold) :
    homPullback (𝟙 P.X ^ (2 : ℤ)) 1 = (2 : ℚ) • LinearMap.id := by
  rw [spec_homPullback_zpow_degree, spec_homPullback_id, pow_one]
  rfl

private theorem double_mon (P : g32t_Sixfold) : IsMonHom (𝟙 P.X ^ (2 : ℤ)) := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two, Hom.mul_def]
  infer_instance

private theorem double_bijective (P : g32t_Sixfold) :
    Function.Bijective (homPullback (𝟙 P.X ^ (2 : ℤ)) 1) := by
  rw [double_pullback_one]
  constructor
  · intro x y h
    exact (smul_right_injective _ (by norm_num : (2 : ℚ) ≠ 0)) h
  · intro y
    refine ⟨(2 : ℚ)⁻¹ • y, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_inv_smul₀ (by norm_num : (2 : ℚ) ≠ 0)]

private theorem double_isogeny (P : g32t_Sixfold) [IsMonHom (𝟙 P.X ^ (2 : ℤ))] :
    ccm2_IsogenyOnPoints (𝟙 P.X ^ (2 : ℤ)) :=
  b60c_isogeny_of_equiv P.X P.X _ (LinearEquiv.ofBijective _ (double_bijective P)) rfl

private theorem double_pullback_pol (P : g32t_Sixfold) :
    homPullback (𝟙 P.X ^ (2 : ℤ)) 2 P.pol = (4 : ℚ) • P.pol := by
  rw [spec_homPullback_zpow_degree, spec_homPullback_id,
    LinearMap.smul_apply, LinearMap.id_apply]
  norm_num

set_option maxHeartbeats 400000 in
/-- Evaluate multiplication by two on the universal sixfold and compare its Weil plane
using both transport statements.
Source: G32 v0.16, §2, Lemma 2.2 (checked against source). -/
theorem wtr_universal_origin_double_isogeny :
    let P := b60b_univ ⟨0, g32m_zero_mem⟩
    let f := 𝟙 P.X ^ (2 : ℤ)
    letI := (torusCohomology_cupProductOf P.X).finite
    IsMonHom f ∧ ccm2_IsogenyOnPoints f ∧
      (∀ v, homPullback f 1 (P.W.J v) = P.W.J (homPullback f 1 v)) ∧
      homPullback f 2 P.pol = (4 : ℚ) • P.pol ∧
      (∃ v : HQ P.X 1, v ≠ 0 ∧ homPullback f 1 v = (2 : ℚ) • v ∧
        homPullback f 1 v ≠ v) ∧
      ∃ hP : wtr_PolarizedWeil 3 P,
        (∃ h : weilCodim P = weilCodim P,
          ((weilPlane P hP.isWeilType).map
            (HQ.castEquiv P.X (congrArg (fun k : ℕ => 2 * k) h)).toLinearMap).map
              (homPullback f (2 * weilCodim P)) = weilPlane P hP.isWeilType) ∧
        ((weilPlane P hP.isWeilType).map
          (HQ.castEquiv P.X (congrArg (fun k : ℕ => 2 * k)
            (rfl : weilCodim P = weilCodim P))).toLinearMap).map
              (homPullback f (2 * weilCodim P)) = weilPlane P hP.isWeilType ∧
        ∃ x ∈ weilPlane P hP.isWeilType, x ≠ 0 ∧
          homPullback f (2 * weilCodim P) x = (64 : ℚ) • x := by
  let P := b60b_univ ⟨0, g32m_zero_mem⟩
  letI := (torusCohomology_cupProductOf P.X).finite
  letI := double_mon P
  have hf := double_isogeny P
  have hJ (v : HQ P.X 1) :
      homPullback (𝟙 P.X ^ (2 : ℤ)) 1 (P.W.J v) =
        P.W.J (homPullback (𝟙 P.X ^ (2 : ℤ)) 1 v) := by
    simp only [double_pullback_one, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  obtain ⟨hP, _, x, hx, hxn, hx64, _, _⟩ := wtr_universal_origin_double_pullback
  refine ⟨inferInstance, hf, hJ, ?_, ?_, hP, ?_, ?_, x, hx, hxn, hx64⟩
  · exact double_pullback_pol P
  · let T := torusCohomology_cupProductOf P.X
    have hdim : 0 < Module.finrank ℚ (HQ P.X 1) := by
      rw [T.finrank_eq, hP.dim_eq]
      decide
    letI := Module.nontrivial_of_finrank_pos hdim
    obtain ⟨v, hv⟩ := exists_ne (0 : HQ P.X 1)
    refine ⟨v, hv, ?_, ?_⟩
    · rw [double_pullback_one, LinearMap.smul_apply, LinearMap.id_apply]
    · rw [double_pullback_one, LinearMap.smul_apply, LinearMap.id_apply]
      intro he
      have hc := (smul_left_injective ℚ hv) (he.trans (one_smul ℚ v).symm)
      norm_num at hc
  · exact wtr_weilPlane_pullback_paper (n := 3) (by decide) _ hf hJ hP hP
  · obtain ⟨_, _, hp⟩ := wtr_weilPlane_pullback (P := P) (Q := P) _ hf hJ hP.isWeilType
    exact hp

set_option maxHeartbeats 400000 in
/-- Apply the generic interface to the chosen universal eightfold at the origin.
Source: G34 v1.5, §6, Theorem 6.2, via the retained universal family. -/
theorem wtr_boundary_origin_algebraicity_transport :
    let F := boundary_g34_universalFamily
    let τ : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    ∃ υ : wtr_Domain 4, dim (F.univ τ).X.left = 8 ∧
      wtr_KIsog (n := 4) (F.univ τ) (F.univ υ) ∧
      (wtr_WeilAlg (n := 4) (F.univ τ) ↔ wtr_WeilAlg (n := 4) (F.univ υ)) := by
  let F := boundary_g34_universalFamily
  let τ : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
  obtain ⟨υ, h⟩ := F.cover (F.univ τ) (F.member τ)
  exact ⟨υ, (F.member τ).polarized.dim_eq, h, wtr_weilAlg_iff_of_KIsog (n := 4) _ _ h⟩

#print axioms wtr_universal_origin_double_isogeny
#print axioms wtr_boundary_origin_algebraicity_transport

#print axioms g34a_theoremA_using_isog_transport
#print axioms g34b_theoremA_of_boundary_using_isog_transport
#print axioms g32h_remainingFields_using_isog_transport
#print axioms wtr_sixfold_weilCodim_eq_three
#print axioms wtr_sixfold_weilPlane_exists_ne_zero
#print axioms wtr_sixfold_double_pullback
#print axioms wtr_sixfold_constant_plane_image_ne
#print axioms wtr_sixfold_transport_plane
#print axioms wtr_universal_origin_double_pullback
#print axioms wtr_universal_origin_algebraicity_transport

end HodgeLean.Papers
