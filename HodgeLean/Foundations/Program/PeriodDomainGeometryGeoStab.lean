module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoHodge
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoTop

@[expose] public section

/-!
# Compact isotropy

The isotropy group of a point of the period domain in `G_ℝ`, in matrix coordinates, is cut out by
closed conditions and preserves the positive definite Hodge norm, so it is bounded; hence it is
compact.
-/

noncomputable section

open Module Set Topology Metric
open scoped TensorProduct ComplexConjugate

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

/-- Complex conjugation read in Euclidean coordinates, as a real-linear map.
Source: Deligne, Publ. Math. IHES 40 (1971), §1.1 (complex conjugation on `ℂ ⊗ V`). -/
def PeriodDomainGeometryGeo_sigmaE : EV →ₗ[ℝ] EV where
  toFun v := d1b_euclid V (sigmaQ V ((d1b_euclid V).symm v))
  map_add' u v := by simp only [map_add]
  map_smul' r v := by
    simp only [RingHom.id_apply]
    rw [show (r • v : EV) = (r : ℂ) • v from (RCLike.real_smul_eq_coe_smul r v), map_smul,
      map_smulₛₗ, map_smul, Complex.conj_ofReal]
    exact (RCLike.real_smul_eq_coe_smul r _).symm

example : EV →ₗ[ℝ] EV := PeriodDomainGeometryGeo_sigmaE (V := V)

theorem PeriodDomainGeometryGeo_continuous_sigmaE :
    Continuous (PeriodDomainGeometryGeo_sigmaE (V := V)) :=
  LinearMap.continuous_of_finiteDimensional _

/-- Evaluation of the endomorphism with matrix `M` at `x`, in Euclidean coordinates.
Source: Bourbaki, *Algèbre*, ch. II, §10 (matrices of endomorphisms). -/
def PeriodDomainGeometryGeo_evalE (x : ℂ ⊗[ℚ] V) : MatV →ₗ[ℂ] EV :=
  (d1b_euclid V).toLinearMap ∘ₗ LinearMap.applyₗ x ∘ₗ (d1b_endCoord V).symm.toLinearMap

example (x : ℂ ⊗[ℚ] V) : MatV →ₗ[ℂ] EV := PeriodDomainGeometryGeo_evalE x

theorem PeriodDomainGeometryGeo_evalE_apply (x : ℂ ⊗[ℚ] V) (M : MatV) :
    PeriodDomainGeometryGeo_evalE x M = d1b_euclid V ((d1b_endCoord V).symm M x) := rfl

theorem PeriodDomainGeometryGeo_continuous_evalE (x : ℂ ⊗[ℚ] V) :
    Continuous (PeriodDomainGeometryGeo_evalE x) :=
  LinearMap.continuous_of_finiteDimensional _

/-- The closed conditions defining the isotropy group in matrix coordinates.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3 (isotropy groups of the period domain). -/
def PeriodDomainGeometryGeo_stabConds (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V) :
    Set MatV :=
  {M | (∀ x, (d1b_endCoord V).symm M (sigmaQ V x) = sigmaQ V ((d1b_endCoord V).symm M x)) ∧
    (∀ x y, Q.baseChange ℂ ((d1b_endCoord V).symm M x) ((d1b_endCoord V).symm M y) =
      Q.baseChange ℂ x y) ∧
    (∀ p, ∀ x ∈ G p, (d1b_endCoord V).symm M x ∈ G p)}

example (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V) : Set MatV :=
  PeriodDomainGeometryGeo_stabConds Q G

theorem PeriodDomainGeometryGeo_isClosed_stabConds (Q : LinearMap.BilinForm ℚ V)
    (G : d1b_Flag V) : IsClosed (PeriodDomainGeometryGeo_stabConds Q G) := by
  simp only [PeriodDomainGeometryGeo_stabConds, setOf_and, setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun x ↦ ?_) <|
    IsClosed.inter (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_) <|
    isClosed_iInter fun p ↦ isClosed_iInter fun x ↦ isClosed_iInter fun hx ↦ ?_
  · have h : {M : MatV | (d1b_endCoord V).symm M (sigmaQ V x) =
        sigmaQ V ((d1b_endCoord V).symm M x)} =
        {M | PeriodDomainGeometryGeo_evalE (sigmaQ V x) M =
          PeriodDomainGeometryGeo_sigmaE (PeriodDomainGeometryGeo_evalE x M)} := by
      ext M
      simp only [mem_setOf_eq, PeriodDomainGeometryGeo_evalE_apply, PeriodDomainGeometryGeo_sigmaE,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]
      exact (d1b_euclid V).injective.eq_iff.symm
    rw [h]
    exact isClosed_eq (PeriodDomainGeometryGeo_continuous_evalE _)
      (PeriodDomainGeometryGeo_continuous_sigmaE.comp (PeriodDomainGeometryGeo_continuous_evalE x))
  · have h : {M : MatV | Q.baseChange ℂ ((d1b_endCoord V).symm M x)
        ((d1b_endCoord V).symm M y) = Q.baseChange ℂ x y} =
        {M | PeriodDomainGeometryGeo_contForm (PeriodDomainGeometryGeo_euclidForm Q)
          (PeriodDomainGeometryGeo_evalE x M) (PeriodDomainGeometryGeo_evalE y M) =
          Q.baseChange ℂ x y} := by
      ext M
      simp only [mem_setOf_eq, PeriodDomainGeometryGeo_contForm_apply,
        PeriodDomainGeometryGeo_euclidForm, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
        PeriodDomainGeometryGeo_evalE_apply, LinearEquiv.symm_apply_apply]
    rw [h]
    exact isClosed_eq (((PeriodDomainGeometryGeo_contForm _).continuous.comp
      (PeriodDomainGeometryGeo_continuous_evalE x)).clm_apply
      (PeriodDomainGeometryGeo_continuous_evalE y)) continuous_const
  · have h : {M : MatV | (d1b_endCoord V).symm M x ∈ G p} =
        PeriodDomainGeometryGeo_evalE x ⁻¹' ((G p).map (d1b_euclid V).toLinearMap : Set EV) := by
      ext M
      simp only [mem_setOf_eq, mem_preimage, PeriodDomainGeometryGeo_evalE_apply, SetLike.mem_coe]
      constructor
      · intro h; exact ⟨_, h, rfl⟩
      · rintro ⟨u, hu, hue⟩
        rwa [(d1b_euclid V).injective hue] at hu
    rw [h]
    exact (Submodule.closed_of_finiteDimensional _).preimage
      (PeriodDomainGeometryGeo_continuous_evalE x)

theorem PeriodDomainGeometryGeo_endCoord_apply (X : Module.End ℂ (ℂ ⊗[ℚ] V))
    (i j : Fin (finrank ℂ (ℂ ⊗[ℚ] V))) :
    d1b_endCoord V X i j =
      d1b_euclid V (X ((d1b_euclid V).symm (EuclideanSpace.single j 1))) i := by
  have hb : (d1b_euclid V).symm (EuclideanSpace.single j 1) = Module.finBasis ℂ _ j := by
    apply (d1b_euclid V).injective
    rw [LinearEquiv.apply_symm_apply]
    ext k
    simp [d1b_euclid, d1_coord, Finsupp.single_apply, eq_comm]
  rw [hb]
  simp [d1b_endCoord, d1b_euclid, d1_coord, LinearMap.toMatrix_apply]

section Bounds

variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)

/-- The Hodge norm read in Euclidean coordinates.
Source: Griffiths, Amer. J. Math. 90 (1968), §2; Schmid, Invent. Math. 22 (1973), §1. -/
def PeriodDomainGeometryGeo_hodgeE (G : d1b_Flag V) (v : EV) : ℝ :=
  d1b_hodgeNormSq n Q G ((d1b_euclid V).symm v)

example (G : d1b_Flag V) (v : EV) : ℝ := PeriodDomainGeometryGeo_hodgeE n Q G v

theorem PeriodDomainGeometryGeo_continuous_hodgeE (G : d1b_Flag V) :
    Continuous (PeriodDomainGeometryGeo_hodgeE n Q G) := by
  set Wl : EV →ₗ[ℂ] EV :=
    (d1b_euclid V).toLinearMap ∘ₗ d1b_weil n G ∘ₗ (d1b_euclid V).symm.toLinearMap
  have hW : Continuous Wl := LinearMap.continuous_of_finiteDimensional _
  have h : PeriodDomainGeometryGeo_hodgeE n Q G = fun v ↦
      (PeriodDomainGeometryGeo_contForm (PeriodDomainGeometryGeo_euclidForm Q) (Wl v)
        (PeriodDomainGeometryGeo_sigmaE v)).re := by
    funext v
    simp only [PeriodDomainGeometryGeo_hodgeE, d1b_hodgeNormSq, d1b_hodgeForm,
      PeriodDomainGeometryGeo_contForm_apply, PeriodDomainGeometryGeo_euclidForm,
      LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, Wl, LinearMap.coe_comp, Function.comp_apply,
      PeriodDomainGeometryGeo_sigmaE, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.symm_apply_apply]
  rw [h]
  exact Complex.continuous_re.comp
    (((PeriodDomainGeometryGeo_contForm _).continuous.comp hW).clm_apply
      PeriodDomainGeometryGeo_continuous_sigmaE)

theorem PeriodDomainGeometryGeo_hodgeE_smul (G : d1b_Flag V) (r : ℝ) (v : EV) :
    PeriodDomainGeometryGeo_hodgeE n Q G ((r : ℂ) • v) =
      r ^ 2 * PeriodDomainGeometryGeo_hodgeE n Q G v := by
  simp only [PeriodDomainGeometryGeo_hodgeE, d1b_hodgeNormSq, d1b_hodgeForm, map_smul,
    map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  rw [Complex.conj_ofReal, ← mul_assoc,
    show (r : ℂ) * (r : ℂ) = ((r ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]

/-- The Hodge norm on the period domain is comparable with the Euclidean norm. -/
theorem PeriodDomainGeometryGeo_hodgeE_bounds {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    ∃ c C : ℝ, 0 < c ∧ ∀ v : EV, c * ‖v‖ ^ 2 ≤ PeriodDomainGeometryGeo_hodgeE n Q G v ∧
      PeriodDomainGeometryGeo_hodgeE n Q G v ≤ C * ‖v‖ ^ 2 := by
  have hpos : ∀ v : EV, v ≠ 0 → 0 < PeriodDomainGeometryGeo_hodgeE n Q G v := fun v hv ↦
    PeriodDomainGeometryGeo_hodgeNormSq_pos n Q f hG
      (by simpa using (d1b_euclid V).symm.injective.ne hv)
  have hzero : PeriodDomainGeometryGeo_hodgeE n Q G 0 = 0 := by
    simp [PeriodDomainGeometryGeo_hodgeE, d1b_hodgeNormSq, d1b_hodgeForm]
  by_cases hne : (sphere (0 : EV) 1).Nonempty
  · have hcont := (PeriodDomainGeometryGeo_continuous_hodgeE n Q G).continuousOn
      (s := sphere (0 : EV) 1)
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : EV) 1).exists_isMinOn hne hcont
    obtain ⟨u₁, hu₁, hmax⟩ := (isCompact_sphere (0 : EV) 1).exists_isMaxOn hne hcont
    have hu₀0 : u₀ ≠ 0 := by
      rintro rfl; simp at hu₀
    refine ⟨PeriodDomainGeometryGeo_hodgeE n Q G u₀, PeriodDomainGeometryGeo_hodgeE n Q G u₁,
      hpos u₀ hu₀0, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [hzero]
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u := ‖v‖⁻¹ • v with hu
    have hus : u ∈ sphere (0 : EV) 1 := by
      rw [mem_sphere_zero_iff_norm, hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hnv.ne']
    have hvu : v = ((‖v‖ : ℝ) : ℂ) • u := by
      rw [Complex.coe_smul, hu, smul_smul, mul_inv_cancel₀ hnv.ne',
        one_smul]
    have hK : PeriodDomainGeometryGeo_hodgeE n Q G v =
        ‖v‖ ^ 2 * PeriodDomainGeometryGeo_hodgeE n Q G u := by
      conv_lhs => rw [hvu]
      exact PeriodDomainGeometryGeo_hodgeE_smul n Q G _ _
    rw [hK]
    constructor
    · rw [mul_comm (PeriodDomainGeometryGeo_hodgeE n Q G u₀)]
      exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin u hus) (sq_nonneg _)
    · rw [mul_comm (PeriodDomainGeometryGeo_hodgeE n Q G u₁)]
      exact mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hmax u hus) (sq_nonneg _)
  · refine ⟨1, 0, one_pos, fun v ↦ ?_⟩
    have hv : v = 0 := by
      by_contra hv
      exact hne ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']⟩
    subst hv
    simp [hzero]

/-- Elements of the isotropy group preserve the Hodge norm. -/
theorem PeriodDomainGeometryGeo_hodgeNormSq_stab {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) (hgG : d1b_act g G = G) (x : ℂ ⊗[ℚ] V) :
    d1b_hodgeNormSq n Q G (g x) = d1b_hodgeNormSq n Q G x := by
  have := PeriodDomainGeometryGeo_hodgeNormSq_act n Q f hg hG x
  rwa [hgG] at this

/-- **The isotropy group of a point of the period domain is compact.** -/
theorem PeriodDomainGeometryGeo_isCompact_stabilizer {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) :
    IsCompact ((fun g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) ↦ d1b_endCoord V g.toLinearMap) ''
      {g | e1bor_IsRealIsometry Q g ∧ d1b_act g G = G}) := by
  have hnd := e1bor_nondegenerate_baseChange hG.1.nondegenerate
  have himage : (fun g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) ↦ d1b_endCoord V g.toLinearMap) ''
      {g | e1bor_IsRealIsometry Q g ∧ d1b_act g G = G} =
      PeriodDomainGeometryGeo_stabConds Q G := by
    ext M
    constructor
    · rintro ⟨g, ⟨hg, hgG⟩, rfl⟩
      simp only [PeriodDomainGeometryGeo_stabConds, mem_setOf_eq, LinearEquiv.symm_apply_apply,
        LinearEquiv.coe_coe]
      refine ⟨hg.sigma, hg.isometry, fun p x hx ↦ ?_⟩
      rw [← hgG]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨hsig, hiso, hinv⟩
      set X := (d1b_endCoord V).symm M
      have hinj : Function.Injective X := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        have hx : X x = 0 := hx
        rw [Submodule.mem_bot]
        refine hnd.1 x fun y ↦ ?_
        rw [← hiso x y, hx, map_zero, LinearMap.zero_apply]
      let g := LinearEquiv.ofInjectiveEndo X hinj
      have hgX : (g : Module.End ℂ (ℂ ⊗[ℚ] V)) = X := rfl
      refine ⟨g, ⟨⟨hsig, hiso⟩, ?_⟩, ?_⟩
      · funext p
        apply Submodule.eq_of_le_of_finrank_eq
        · rintro _ ⟨x, hx, rfl⟩
          exact hinv p x hx
        · exact LinearEquiv.finrank_map_eq g (G p)
      · show d1b_endCoord V X = M
        simp [X]
  rw [himage]
  obtain ⟨c, C, hc, hb⟩ := PeriodDomainGeometryGeo_hodgeE_bounds n Q f hG
  set R := Real.sqrt (C / c)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : MatV) R)
    (PeriodDomainGeometryGeo_isClosed_stabConds Q G) ?_
  rw [← himage]
  rintro _ ⟨g, ⟨hg, hgG⟩, rfl⟩
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [pi_norm_le_iff_of_nonneg hR]
  intro j
  show ‖d1b_endCoord V (g : Module.End ℂ (ℂ ⊗[ℚ] V)) i j‖ ≤ R
  rw [PeriodDomainGeometryGeo_endCoord_apply]
  set u : EV := EuclideanSpace.single j 1
  set w : EV := d1b_euclid V (g ((d1b_euclid V).symm u))
  refine (PiLp.norm_apply_le w i).trans ?_
  have hu : ‖u‖ = 1 := by simp [u]
  have h1 := (hb w).1
  have h2 := (hb u).2
  have hK : PeriodDomainGeometryGeo_hodgeE n Q G w = PeriodDomainGeometryGeo_hodgeE n Q G u := by
    simp only [PeriodDomainGeometryGeo_hodgeE, w, LinearEquiv.symm_apply_apply]
    exact PeriodDomainGeometryGeo_hodgeNormSq_stab n Q f hG hg hgG _
  rw [hu] at h2
  have hw2 : ‖w‖ ^ 2 ≤ C / c := by
    rw [le_div_iff₀ hc]
    nlinarith
  calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ R := Real.sqrt_le_sqrt hw2

end Bounds

end HodgeLean.Foundations.Program
