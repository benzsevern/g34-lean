module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryAstNorm
public import HodgeLean.Foundations.Program.PeriodDomainGeometryAstProjection
public import HodgeLean.Foundations.Program.PeriodDomainGeometryAstLength

@[expose] public section

noncomputable section
open Module Set Filter Topology MeasureTheory
open scoped TensorProduct ENNReal UpperHalfPlane
namespace HodgeLean.Foundations.Program
open HodgeBlocks
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

open scoped Classical in
/-- The scalar Siegel coordinate, extended by zero when the projection is undefined.
Source: Siegel, Amer. J. Math. 65 (1943), §§2--3. -/
def PeriodDomainGeometryAst_siegelScalar (Q : LinearMap.BilinForm ℚ V)
    (F L : Submodule ℂ (ℂ ⊗[ℚ] V)) (v : ℂ ⊗[ℚ] V) : ℂ :=
  if h : IsCompl F L then Q.baseChange ℂ v (F.projection L h v) else 0

/-- The variation of the projection along a fixed Lagrangian.
Source: Siegel, Amer. J. Math. 65 (1943), §§2--3. -/
def PeriodDomainGeometryAst_siegelVariation (Q : LinearMap.BilinForm ℚ V)
    {F L : Submodule ℂ (ℂ ⊗[ℚ] V)} (hc : IsCompl F L)
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) (v : ℂ ⊗[ℚ] V) : ℂ :=
  Q.baseChange ℂ v (X (F.projection L hc v) - F.projection L hc (X (F.projection L hc v)))

theorem PeriodDomainGeometryAst_siegelScalar_eq {Q : LinearMap.BilinForm ℚ V}
    (hQ : ∀ x y, Q x y = -Q y x) {F L : Submodule ℂ (ℂ ⊗[ℚ] V)}
    (hF : e1bor_IsSiegelPoint Q F) (hL : e1bor_IsRealLagrangian Q L)
    {v : ℂ ⊗[ℚ] V} (hv : sigmaQ V v = v) (hvL : v ∉ L) :
    PeriodDomainGeometryAst_siegelScalar Q F L v = (e1bor_siegelFun hQ hF hL hv hvL : ℂ) := by
  simp only [PeriodDomainGeometryAst_siegelScalar,
    dif_pos (hF.isCompl_realLagrangian hL), e1bor_siegelFun]

/-- The Siegel condition at step one is preserved throughout a fixed period domain.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3. -/
theorem PeriodDomainGeometryAst_siegelPoint_transport {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G H : d1b_Flag V} (hG : G ∈ d1_PeriodDomain 1 Q f)
    (hH : H ∈ d1_PeriodDomain 1 Q f) (hS : e1bor_IsSiegelPoint Q (G 1)) :
    e1bor_IsSiegelPoint Q (H 1) := by
  obtain ⟨g, hg, heq⟩ := PeriodDomainGeometryGeo_act_transitive hG hH
  rw [← heq]
  change e1bor_IsSiegelPoint Q ((G 1).map g.toLinearMap)
  have hconj : ((G 1).map g.toLinearMap).map (sigmaQ V) =
      ((G 1).map (sigmaQ V)).map g.toLinearMap := by
    ext x
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨sigmaQ V y, ⟨y, hy, rfl⟩, hg.sigma y⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (hg.sigma y).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hconj]
    exact Submodule.isCompl_map g hS.isCompl
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hg.isometry x y).trans (hS.isotropic x hx y hy)
  · rintro _ ⟨x, hx, rfl⟩ hne
    have hx0 : x ≠ 0 := fun h ↦ hne (by simp [h])
    change 0 < (Complex.I * Q.baseChange ℂ (g x) (sigmaQ V (g x))).re
    rw [← hg.sigma, hg.isometry]
    exact hS.pos x hx hx0

/-- Explicit differentiation of the scalar Siegel coordinate along an admissible curve.
Source: Siegel, Amer. J. Math. 65 (1943), §§2--3. -/
theorem PeriodDomainGeometryAst_siegelFun_deriv {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {γ : ℝ → d1b_Flag V} (hγ : d1b_IsAdmissible 1 Q f γ)
    {L : Submodule ℂ (ℂ ⊗[ℚ] V)} (hL : e1bor_IsRealLagrangian Q L)
    (v : ℂ ⊗[ℚ] V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hS : e1bor_IsSiegelPoint Q (γ t 1)) :
    HasDerivWithinAt (fun s ↦ PeriodDomainGeometryAst_siegelScalar Q (γ s 1) L v)
      (PeriodDomainGeometryAst_siegelVariation Q (hS.isCompl_realLagrangian hL)
        (PeriodDomainGeometryAst_velocity Q γ t) v) (Icc 0 1) t := by
  classical
  let e := d1b_euclid V
  let Y := fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s)).1
  let X := PeriodDomainGeometryAst_velocity Q γ t
  let T := fun s ↦ PeriodDomainGeometryGeo_expOp V (Y s)
  let U := fun s ↦ (γ s 1).map e.toLinearMap
  let K := L.map e.toLinearMap
  have hc := hS.isCompl_realLagrangian hL
  have hcE : IsCompl (U t) K := Submodule.isCompl_map e hc
  obtain ⟨hcell, hY0⟩ := PeriodDomainGeometryGeo_curve_chart hγ ht
  have hdY : HasDerivWithinAt Y (derivWithin Y (Icc 0 1) t) (Icc 0 1) t :=
    ((hγ.2.2 t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have hnil : IsNilpotent X :=
    PeriodDomainGeometryGeo_isNilpotent_of_raises (d1b_conj (γ t))
      (PeriodDomainGeometryGeo_conj_mem (hγ.1 t ht)).1.1 X
      (PeriodDomainGeometryAst_velocity_mem hγ ht).2
  obtain ⟨D, hD, hDn⟩ := PeriodDomainGeometryGeo_hasFDerivAt_expOp_zero (V := V)
  have hD' : HasFDerivAt (PeriodDomainGeometryGeo_expOp V) D (Y t) := by
    rw [show Y t = 0 from hY0]
    exact hD
  have hT : HasDerivWithinAt T (PeriodDomainGeometryGeo_theta V X) (Icc 0 1) t := by
    have h := hD'.comp_hasDerivWithinAt t hdY
    rw [hDn _ hnil] at h
    exact h
  have hT0 : T t = 1 := by
    simp only [T, show Y t = 0 from hY0, PeriodDomainGeometryGeo_expOp, map_zero,
      PeriodDomainGeometryGeo_expNil_zero, map_one]
  have hSs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : e1bor_IsSiegelPoint Q (γ s 1) :=
    PeriodDomainGeometryAst_siegelPoint_transport (hγ.1 t ht) (hγ.1 s hs) hS
  have hcomp : ∀ᶠ s in 𝓝[Icc 0 1] t, IsCompl (U s) K := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Submodule.isCompl_map e ((hSs s hs).isCompl_realLagrangian hL)
  have hU : ∀ᶠ s in 𝓝[Icc 0 1] t,
      U s = (U t).map (T s : _ →ₗ[ℂ] _) := by
    filter_upwards [hcell] with s hs
    change (γ s 1).map e.toLinearMap = ((γ t 1).map e.toLinearMap).map _
    rw [← hs]
    change ((γ t 1).map (e1_expNil ((d1b_endCoord V).symm (Y s)))).map e.toLinearMap = _
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
      T, PeriodDomainGeometryGeo_expOp, PeriodDomainGeometryGeo_theta_apply,
      show d1b_euclid V = e from rfl, LinearEquiv.symm_apply_apply]
  have hp := PeriodDomainGeometryAst_hasDerivWithinAt_projection U K ht hT hT0 hcE hcomp hU (e v)
  let q : _ →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap
    ((Q.baseChange ℂ v) ∘ₗ e.symm.toLinearMap)).restrictScalars ℝ
  have hd := q.hasFDerivAt.comp_hasDerivWithinAt t hp
  have heq : (fun s ↦ PeriodDomainGeometryAst_siegelScalar Q (γ s 1) L v) =ᶠ[𝓝[Icc 0 1] t]
      (fun s ↦ q (if h : IsCompl (U s) K then (U s).projection K h (e v) else 0)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hcs := (hSs s hs).isCompl_realLagrangian hL
    have hces : IsCompl (U s) K := Submodule.isCompl_map e hcs
    simp only [PeriodDomainGeometryAst_siegelScalar, dif_pos hcs, dif_pos hces]
    change _ = q (((γ s 1).map e.toLinearMap).projection (L.map e.toLinearMap)
      (Submodule.isCompl_map e hcs) (e v))
    rw [PeriodDomainGeometryAst_projection_map e hcs v]
    simp only [q, ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hd' := hd.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ht)
  convert hd' using 1
  change PeriodDomainGeometryAst_siegelVariation Q hc X v =
    q (PeriodDomainGeometryGeo_theta V X
      (((γ t 1).map e.toLinearMap).projection (L.map e.toLinearMap) hcE (e v)) -
      ((γ t 1).map e.toLinearMap).projection (L.map e.toLinearMap) hcE
        (PeriodDomainGeometryGeo_theta V X
          (((γ t 1).map e.toLinearMap).projection (L.map e.toLinearMap) hcE (e v))))
  rw [PeriodDomainGeometryAst_projection_map e hc v]
  simp only [PeriodDomainGeometryGeo_theta_apply, show d1b_euclid V = e from rfl,
    LinearEquiv.symm_apply_apply]
  rw [PeriodDomainGeometryAst_projection_map e hc, ← map_sub]
  simp only [q, ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- Isotropy reduces the Siegel variation to a quadratic expression on the positive subspace.
Source: Siegel, Amer. J. Math. 65 (1943), §§2--3. -/
theorem PeriodDomainGeometryAst_siegelVariation_eq {Q : LinearMap.BilinForm ℚ V}
    {F L : Submodule ℂ (ℂ ⊗[ℚ] V)} (hS : e1bor_IsSiegelPoint Q F)
    (hL : e1bor_IsRealLagrangian Q L) (X : Module.End ℂ (ℂ ⊗[ℚ] V))
    (v : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryAst_siegelVariation Q (hS.isCompl_realLagrangian hL) X v =
      Q.baseChange ℂ (F.projection L (hS.isCompl_realLagrangian hL) v)
        (X (F.projection L (hS.isCompl_realLagrangian hL) v)) := by
  let hc := hS.isCompl_realLagrangian hL
  let u := F.projection L hc v
  let w := X u - F.projection L hc (X u)
  have hu : u ∈ F := Submodule.projection_apply_mem hc v
  have hw : w ∈ L := Submodule.sub_projection_mem hc (X u)
  have hv : v - u ∈ L := Submodule.sub_projection_mem hc v
  change Q.baseChange ℂ v w = Q.baseChange ℂ u (X u)
  calc
    Q.baseChange ℂ v w = Q.baseChange ℂ (u + (v - u)) w := by rw [add_sub_cancel]
    _ = Q.baseChange ℂ u w := by
      rw [map_add, LinearMap.add_apply, hL.isotropic _ hv _ hw, add_zero]
    _ = Q.baseChange ℂ u (X u) := by
      change Q.baseChange ℂ u (X u - F.projection L hc (X u)) = _
      rw [map_sub, hS.isotropic _ hu _ (Submodule.projection_apply_mem hc _), sub_zero]

theorem PeriodDomainGeometryFS_Iexp_one_sign (p : ℤ) :
    Iexp (2 * p - 1) = Complex.I ∨ Iexp (2 * p - 1) = -Complex.I := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  unfold Iexp
  change (Complex.I ^ (2 * p - 1)) ^ (2 : ℤ) = Complex.I ^ (2 : ℤ)
  rw [← zpow_mul]
  rw [show (2 * p - 1) * 2 = 4 * (p - 1) + 2 by ring,
    zpow_add₀ Complex.I_ne_zero, zpow_mul]
  norm_num [Complex.I_pow_four]

theorem PeriodDomainGeometryFS_weil_siegel {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain 1 Q f)
    (hS : e1bor_IsSiegelPoint Q (G 1)) {u : ℂ ⊗[ℚ] V} (hu : u ∈ G 1) :
    d1b_weil 1 G u = Complex.I • u := by
  classical
  obtain ⟨c, hc⟩ := hG.1.hodge.separated
  rw [← PeriodDomainGeometryGeo_sum_hodgeProj hG hc u]
  simp only [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hzero : d1b_hodgeProj 1 G p u = 0
  · simp [hzero]
  have hp1 : 1 ≤ p := by
    by_contra h
    exact hzero (PeriodDomainGeometryGeo_hodgeProj_eq_zero_of_lt hG (by omega) hu)
  have hz := PeriodDomainGeometryGeo_hodgeProj_mem hG p u
  have hz' := hz
  simp only [d1_hodgePiece, if_pos (show p + (1 - p) = 1 by omega)] at hz'
  have hz1 : d1b_hodgeProj 1 G p u ∈ G 1 :=
    hG.1.hodge.antitone hp1 hz'.1
  rw [PeriodDomainGeometryGeo_weil_apply_of_mem 1 Q f hG p hz]
  rcases PeriodDomainGeometryFS_Iexp_one_sign p with hs | hs
  · rw [hs]
  · have hpos := PeriodDomainGeometryGeo_hodgeNormSq_pos_of_mem 1 Q f hG p hz hzero
    have hpos' := hS.pos _ hz1 hzero
    unfold e1bor_hq at hpos'
    unfold d1b_hodgeNormSq d1b_hodgeForm at hpos
    rw [PeriodDomainGeometryGeo_weil_apply_of_mem 1 Q f hG p hz, hs] at hpos
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, neg_mul, Complex.neg_re] at hpos
    linarith

/-- The Hodge Cauchy--Schwarz estimate needed for the scalar Siegel coordinate.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §§3 and 8. -/
theorem PeriodDomainGeometryAst_siegel_quadratic_bound {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain 1 Q f)
    (hS : e1bor_IsSiegelPoint Q (G 1))
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)} (hX : X ∈ d1b_nil Q (d1b_conj G))
    {u : ℂ ⊗[ℚ] V} (hu : u ∈ G 1) :
    ‖Q.baseChange ℂ u (X u)‖ ≤ Real.sqrt (d1b_gsNormSq 1 Q G X) * e1bor_hq Q u := by
  have hK : d1b_hodgeNormSq 1 Q G (sigmaQ V u) = d1b_hodgeNormSq 1 Q G u := by
    unfold d1b_hodgeNormSq
    rw [PeriodDomainGeometryFS_hodgeForm_sigma hG]
    rfl
  have hb := PeriodDomainGeometryFS_hodgeForm_pair_bound hG X u (sigmaQ V u) hK
  have hn : ‖d1b_hodgeForm 1 Q G (X u) (sigmaQ V u)‖ = ‖Q.baseChange ℂ u (X u)‖ := by
    rw [PeriodDomainGeometryFS_hodgeForm_herm hG (sigmaQ V u) (X u), norm_star]
    have hs := PeriodDomainGeometryFS_hodgeForm_sigma hG u (sigmaQ V (X u))
    rw [sigmaQ_involutive] at hs
    rw [hs, norm_star]
    unfold d1b_hodgeForm
    rw [PeriodDomainGeometryFS_weil_siegel hG hS hu, sigmaQ_involutive]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
  have hKu : d1b_hodgeNormSq 1 Q G u = e1bor_hq Q u := by
    unfold d1b_hodgeNormSq d1b_hodgeForm
    rw [PeriodDomainGeometryFS_weil_siegel hG hS hu]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, e1bor_hq]
  rwa [hn, hKu] at hb

/-- The pointwise Cauchy--Schwarz estimate, without curve or integral parameters.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §§3 and 8. -/
theorem PeriodDomainGeometryAst_siegelVariation_bound {Q : LinearMap.BilinForm ℚ V}
    (hQ : ∀ x y, Q x y = -Q y x) {f : ℤ → ℕ} {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain 1 Q f) (hS : e1bor_IsSiegelPoint Q (G 1))
    {L : Submodule ℂ (ℂ ⊗[ℚ] V)} (hL : e1bor_IsRealLagrangian Q L)
    {v : ℂ ⊗[ℚ] V} (hv : sigmaQ V v = v) (hvL : v ∉ L)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)} (hX : X ∈ d1b_nil Q (d1b_conj G)) :
    ‖PeriodDomainGeometryAst_siegelVariation Q (hS.isCompl_realLagrangian hL) X v‖ /
      (e1bor_siegelFun hQ hS hL hv hvL).im ≤ 2 * Real.sqrt (d1b_gsNormSq 1 Q G X) := by
  rw [PeriodDomainGeometryAst_siegelVariation_eq hS hL X v]
  apply (div_le_iff₀ (e1bor_siegelFun hQ hS hL hv hvL).im_pos).mpr
  have him : (e1bor_siegelFun hQ hS hL hv hvL).im =
      e1bor_hq Q ((G 1).projection L (hS.isCompl_realLagrangian hL) v) / 2 := by
    exact e1bor_im_siegelFun hQ hL hv
      (Submodule.sub_projection_mem (hS.isCompl_realLagrangian hL) v) (by rw [add_sub_cancel])
  rw [him]
  have h := PeriodDomainGeometryAst_siegel_quadratic_bound hG hS hX
    (Submodule.projection_apply_mem (hS.isCompl_realLagrangian hL) v)
  nlinarith

end HodgeLean.Foundations.Program
