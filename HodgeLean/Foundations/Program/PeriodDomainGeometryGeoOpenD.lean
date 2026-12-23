module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoStab
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoChart

@[expose] public section

/-!
# The period domain is open in the compact dual

The Hermitian form `Q_ℂ(x, σy)` is represented on Euclidean coordinates by a fixed operator `R`,
so the conjugate `σ(F^p)^⊥` of the orthogonal complement is the kernel of `P_{F^p} R`. The Hodge
condition at step `p` is the invertibility of `P R P + 1 - P`, the projections onto the steps
along the conjugate steps are `(P R P + 1 - P)⁻¹ P R`, and the Weil operator is a combination of
them. Positivity of the Hodge norm then propagates from a point of `D` to a neighbourhood by
compactness of the unit sphere.
-/

noncomputable section

open Module Set Topology
open scoped TensorProduct ComplexConjugate InnerProductSpace

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem PeriodDomainGeometryGeo_isOpen_isUnit : IsOpen {T : E →L[ℂ] E | IsUnit T} := Units.isOpen

theorem PeriodDomainGeometryGeo_continuousAt_inverse (u : (E →L[ℂ] E)ˣ) :
    ContinuousAt Ring.inverse (u : E →L[ℂ] E) := NormedRing.inverse_continuousAt u

end Generic

section Herm

variable (Q : LinearMap.BilinForm ℚ V)

/-- The functional `w ↦ Q_ℂ(w, σx)` in Euclidean coordinates.
Source: Griffiths, Amer. J. Math. 90 (1968), §2 (the Hermitian form `Q(x, σy)`). -/
def PeriodDomainGeometryGeo_hermFun (x : EV) : EV →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((Q.baseChange ℂ).flip (sigmaQ V ((d1b_euclid V).symm x)) ∘ₗ (d1b_euclid V).symm.toLinearMap)

example (x : EV) : EV →L[ℂ] ℂ := PeriodDomainGeometryGeo_hermFun Q x

theorem PeriodDomainGeometryGeo_hermFun_apply (x w : EV) :
    PeriodDomainGeometryGeo_hermFun Q x w =
      Q.baseChange ℂ ((d1b_euclid V).symm w) (sigmaQ V ((d1b_euclid V).symm x)) := rfl

/-- The operator `R` representing `Q_ℂ(w, σx) = ⟪R x, w⟫`.
Source: Reed--Simon, *Functional Analysis* I, Theorem II.4 (Riesz representation). -/
def PeriodDomainGeometryGeo_herm : EV →L[ℂ] EV :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (InnerProductSpace.toDual ℂ EV).symm (PeriodDomainGeometryGeo_hermFun Q x)
      map_add' := fun x y ↦ by
        rw [← map_add]
        congr 1
        ext w
        simp [PeriodDomainGeometryGeo_hermFun_apply]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        have : PeriodDomainGeometryGeo_hermFun Q (c • x) =
            (starRingEnd ℂ c) • PeriodDomainGeometryGeo_hermFun Q x := by
          ext w
          simp [PeriodDomainGeometryGeo_hermFun_apply, map_smulₛₗ]
        rw [this, LinearIsometryEquiv.map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply] }

example : EV →L[ℂ] EV := PeriodDomainGeometryGeo_herm Q

theorem PeriodDomainGeometryGeo_inner_herm (x w : EV) :
    ⟪PeriodDomainGeometryGeo_herm Q x, w⟫_ℂ =
      Q.baseChange ℂ ((d1b_euclid V).symm w) (sigmaQ V ((d1b_euclid V).symm x)) := by
  simp only [PeriodDomainGeometryGeo_herm, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, InnerProductSpace.toDual_symm_apply, PeriodDomainGeometryGeo_hermFun_apply]

/-- The kernel of `P_W R` is the conjugate of the orthogonal complement of `W`. -/
theorem PeriodDomainGeometryGeo_proj_herm_eq_zero_iff (W : Submodule ℂ (ℂ ⊗[ℚ] V)) (x : EV) :
    d1b_proj W (PeriodDomainGeometryGeo_herm Q x) = 0 ↔
      ∀ w ∈ W, Q.baseChange ℂ w (sigmaQ V ((d1b_euclid V).symm x)) = 0 := by
  rw [d1b_proj, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  constructor
  · intro h w hw
    have := h (d1b_euclid V w) ⟨w, hw, rfl⟩
    rw [← inner_conj_symm, PeriodDomainGeometryGeo_inner_herm, LinearEquiv.symm_apply_apply] at this
    simpa using this
  · rintro h _ ⟨w, hw, rfl⟩
    rw [← inner_conj_symm, PeriodDomainGeometryGeo_inner_herm]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [h w hw, map_zero]

/-- The operator `P R P + 1 - P`.
Source: Kato, *Perturbation Theory for Linear Operators*, §I.4.6 (pairs of projections). -/
def PeriodDomainGeometryGeo_hodgeOp (P : EV →L[ℂ] EV) : EV →L[ℂ] EV :=
  P * PeriodDomainGeometryGeo_herm Q * P + (1 - P)

example (P : EV →L[ℂ] EV) : EV →L[ℂ] EV := PeriodDomainGeometryGeo_hodgeOp Q P

theorem PeriodDomainGeometryGeo_continuous_hodgeOp :
    Continuous (PeriodDomainGeometryGeo_hodgeOp Q) := by
  unfold PeriodDomainGeometryGeo_hodgeOp
  fun_prop

theorem PeriodDomainGeometryGeo_mem_conjOrth_iff (W : Submodule ℂ (ℂ ⊗[ℚ] V)) (x : EV) :
    x ∈ (((Q.baseChange ℂ).orthogonal W).map (sigmaQ V)).map (d1b_euclid V).toLinearMap ↔
      d1b_proj W (PeriodDomainGeometryGeo_herm Q x) = 0 := by
  rw [PeriodDomainGeometryGeo_proj_herm_eq_zero_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, d1hs_mem_map_sigmaQ, LinearMap.BilinForm.mem_orthogonal_iff] at hy
    intro w hw
    simpa using hy w hw
  · intro h
    refine ⟨(d1b_euclid V).symm x, ?_, by simp⟩
    rw [SetLike.mem_coe, d1hs_mem_map_sigmaQ, LinearMap.BilinForm.mem_orthogonal_iff]
    exact fun w hw ↦ h w hw

theorem PeriodDomainGeometryGeo_hodgeOp_eq_zero {W : Submodule ℂ (ℂ ⊗[ℚ] V)} {y : EV}
    (hy : PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj W) y = 0) :
    y ∈ W.map (d1b_euclid V).toLinearMap ∧ d1b_proj W (PeriodDomainGeometryGeo_herm Q y) = 0 := by
  set P := d1b_proj W
  have hP : ∀ z, P (P z) = P z := fun z ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ z)
  have h1 : P (PeriodDomainGeometryGeo_hodgeOp Q P y) = P (PeriodDomainGeometryGeo_herm Q (P y)) := by
    simp only [PeriodDomainGeometryGeo_hodgeOp, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      map_add, map_sub, hP, sub_self, add_zero]
  have h2 : PeriodDomainGeometryGeo_hodgeOp Q P y - P (PeriodDomainGeometryGeo_hodgeOp Q P y) =
      y - P y := by
    simp only [PeriodDomainGeometryGeo_hodgeOp, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      map_add, map_sub, hP]
    abel
  rw [hy, map_zero, sub_zero] at h2
  have hyW : P y = y := (sub_eq_zero.mp h2.symm).symm
  rw [hy, map_zero, hyW] at h1
  exact ⟨Submodule.starProjection_eq_self_iff.mp hyW, h1.symm⟩

/-- The Hodge condition at a step is the invertibility of `P R P + 1 - P`. -/
theorem PeriodDomainGeometryGeo_isCompl_iff_hodgeOp (W : Submodule ℂ (ℂ ⊗[ℚ] V))
    (hdim : finrank ℂ W + finrank ℂ ((Q.baseChange ℂ).orthogonal W) = finrank ℂ (ℂ ⊗[ℚ] V)) :
    IsCompl W (((Q.baseChange ℂ).orthogonal W).map (sigmaQ V)) ↔
      IsUnit (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj W)) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hbij : Function.Injective (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj W)) ↔
      Function.Bijective (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj W)) :=
    ⟨fun h ↦ ⟨h, LinearMap.injective_iff_surjective
      (f := (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj W) : EV →ₗ[ℂ] EV)) |>.mp h⟩, fun h ↦ h.1⟩
  rw [← hbij]
  constructor
  · intro hc
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨hyW, hyK⟩ := PeriodDomainGeometryGeo_hodgeOp_eq_zero Q hy
    obtain ⟨x, hx, rfl⟩ := hyW
    have hxK := (PeriodDomainGeometryGeo_mem_conjOrth_iff Q W _).mpr hyK
    obtain ⟨x', hx', hxx'⟩ := hxK
    rw [(d1b_euclid V).injective hxx'] at hx'
    have := Submodule.disjoint_def.mp hc.disjoint x hx hx'
    simp [this]
  · intro hinj
    refine ⟨Submodule.disjoint_def.mpr fun x hx hxK ↦ ?_, ?_⟩
    · have hK : d1b_proj W (PeriodDomainGeometryGeo_herm Q (d1b_euclid V x)) = 0 :=
        (PeriodDomainGeometryGeo_mem_conjOrth_iff Q W _).mp ⟨x, hxK, rfl⟩
      have hPx : d1b_proj W (d1b_euclid V x) = d1b_euclid V x :=
        Submodule.starProjection_eq_self_iff.mpr ⟨x, hx, rfl⟩
      have : PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj W) (d1b_euclid V x) = 0 := by
        simp only [PeriodDomainGeometryGeo_hodgeOp, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.one_apply, hPx, hK, sub_self, add_zero]
      have := hinj (this.trans (map_zero _).symm)
      simpa using this
    · rw [codisjoint_iff]
      apply Submodule.eq_top_of_finrank_eq
      have hd : Disjoint W (((Q.baseChange ℂ).orthogonal W).map (sigmaQ V)) := by
        rw [Submodule.disjoint_def]
        intro x hx hxK
        have hK : d1b_proj W (PeriodDomainGeometryGeo_herm Q (d1b_euclid V x)) = 0 :=
          (PeriodDomainGeometryGeo_mem_conjOrth_iff Q W _).mp ⟨x, hxK, rfl⟩
        have hPx : d1b_proj W (d1b_euclid V x) = d1b_euclid V x :=
          Submodule.starProjection_eq_self_iff.mpr ⟨x, hx, rfl⟩
        have : PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj W) (d1b_euclid V x) = 0 := by
          simp only [PeriodDomainGeometryGeo_hodgeOp, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.one_apply, hPx, hK, sub_self, add_zero]
        have := hinj (this.trans (map_zero _).symm)
        simpa using this
      have h := Submodule.finrank_sup_add_finrank_inf_eq W
        (((Q.baseChange ℂ).orthogonal W).map (sigmaQ V))
      rw [hd.eq_bot, finrank_bot, add_zero, WeilAction.finrank_map_sigmaQ] at h
      omega

theorem PeriodDomainGeometryGeo_theta_projection_apply {U K : Submodule ℂ (ℂ ⊗[ℚ] V)}
    (h : IsCompl U K) (v : EV) :
    PeriodDomainGeometryGeo_theta V (U.projection K h) v =
      (U.map (d1b_euclid V).toLinearMap).projection (K.map (d1b_euclid V).toLinearMap)
        (Submodule.isCompl_map (d1b_euclid V) h) v := by
  rw [PeriodDomainGeometryGeo_theta_apply]
  set w := (d1b_euclid V).symm v
  have ha : U.projection K h w ∈ U := Submodule.projection_apply_mem _ _
  have hb : w - U.projection K h w ∈ K := by
    have := Submodule.projection_apply_mem h.symm w
    rwa [Submodule.projection_eq_self_sub_projection] at this
  have ha' : d1b_euclid V (U.projection K h w) ∈ U.map (d1b_euclid V).toLinearMap := ⟨_, ha, rfl⟩
  have hb' : d1b_euclid V (w - U.projection K h w) ∈ K.map (d1b_euclid V).toLinearMap :=
    ⟨_, hb, rfl⟩
  have hv : v = d1b_euclid V (U.projection K h w) + d1b_euclid V (w - U.projection K h w) := by
    rw [← map_add, add_sub_cancel, LinearEquiv.apply_symm_apply]
  conv_rhs => rw [hv]
  rw [map_add, Submodule.projection_apply_of_mem_left _ ha',
    Submodule.projection_apply_of_mem_right _ hb', add_zero]

/-- The projection onto a step along its conjugate orthogonal complement. -/
theorem PeriodDomainGeometryGeo_theta_hodgeProjection {W : Submodule ℂ (ℂ ⊗[ℚ] V)}
    (h : IsCompl W (((Q.baseChange ℂ).orthogonal W).map (sigmaQ V))) :
    PeriodDomainGeometryGeo_theta V (W.projection _ h) =
      Ring.inverse (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj W)) * d1b_proj W *
        PeriodDomainGeometryGeo_herm Q := by
  set P := d1b_proj W
  have hP : ∀ z, P (P z) = P z := fun z ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ z)
  have hdim : finrank ℂ W + finrank ℂ ((Q.baseChange ℂ).orthogonal W) = finrank ℂ (ℂ ⊗[ℚ] V) := by
    have := Submodule.finrank_add_eq_of_isCompl h
    rwa [WeilAction.finrank_map_sigmaQ] at this
  obtain ⟨u, hu⟩ := (PeriodDomainGeometryGeo_isCompl_iff_hodgeOp Q W hdim).mp h
  replace hu : (u : EV →L[ℂ] EV) = PeriodDomainGeometryGeo_hodgeOp Q P := hu
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [PeriodDomainGeometryGeo_theta_projection_apply]
  set y := Ring.inverse (PeriodDomainGeometryGeo_hodgeOp Q P) (P (PeriodDomainGeometryGeo_herm Q v))
  have hy : PeriodDomainGeometryGeo_hodgeOp Q P y = P (PeriodDomainGeometryGeo_herm Q v) := by
    simp only [y, ← hu, Ring.inverse_unit]
    rw [← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply]
  have h2 : PeriodDomainGeometryGeo_hodgeOp Q P y - P (PeriodDomainGeometryGeo_hodgeOp Q P y) =
      y - P y := by
    simp only [PeriodDomainGeometryGeo_hodgeOp, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      map_add, map_sub, hP]
    abel
  rw [hy, hP, sub_self] at h2
  have hyW : P y = y := (sub_eq_zero.mp h2.symm).symm
  have h1 : P (PeriodDomainGeometryGeo_hodgeOp Q P y) = P (PeriodDomainGeometryGeo_herm Q (P y)) := by
    simp only [PeriodDomainGeometryGeo_hodgeOp, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      map_add, map_sub, hP, sub_self, add_zero]
  rw [hy, hP, hyW] at h1
  have hvy : v - y ∈ (((Q.baseChange ℂ).orthogonal W).map (sigmaQ V)).map (d1b_euclid V).toLinearMap := by
    rw [PeriodDomainGeometryGeo_mem_conjOrth_iff, map_sub, map_sub, h1, sub_self]
  have hyW' : y ∈ W.map (d1b_euclid V).toLinearMap := Submodule.starProjection_eq_self_iff.mp hyW
  have hdec : v = y + (v - y) := by abel
  conv_lhs => rw [hdec]
  rw [map_add, Submodule.projection_apply_of_mem_left _ hyW',
    Submodule.projection_apply_of_mem_right _ hvy, add_zero]
  rfl

end Herm

section Weil

variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

variable (Q) in
/-- The projection onto `F^p` along `σ(F^p)^⊥`, in Euclidean coordinates.
Source: Kato, *Perturbation Theory for Linear Operators*, §I.4.6; Griffiths, Amer. J. Math. 90 (1968), §2. -/
def PeriodDomainGeometryGeo_obl (G : d1b_Flag V) (p : ℤ) : EV →L[ℂ] EV :=
  Ring.inverse (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G p))) * d1b_proj (G p) *
    PeriodDomainGeometryGeo_herm Q

example (G : d1b_Flag V) : EV →L[ℂ] EV := PeriodDomainGeometryGeo_obl Q G 0

variable (n Q) in
/-- The Weil operator assembled from the projections along the conjugate steps.
Source: Weil, *Introduction à l'étude des variétés kählériennes* (1958); Deligne, Publ. Math. IHES 40 (1971), §2.1. -/
def PeriodDomainGeometryGeo_weilE (a c : ℤ) (G : d1b_Flag V) : EV →L[ℂ] EV :=
  ∑ p ∈ Finset.Icc a c, Iexp (2 * p - n) •
    (PeriodDomainGeometryGeo_obl Q G p - PeriodDomainGeometryGeo_obl Q G (p + 1))

example (G : d1b_Flag V) : EV →L[ℂ] EV := PeriodDomainGeometryGeo_weilE n Q 0 0 G

theorem PeriodDomainGeometryGeo_orth_eq {G : d1b_Flag V} (hG : G ∈ d1b_CompactDual n Q f)
    (p : ℤ) : (Q.baseChange ℂ).orthogonal (G p) = G (n - p + 1) := (hG.1.orthogonal p).symm

theorem PeriodDomainGeometryGeo_dim_orth {G : d1b_Flag V} (hG : G ∈ d1b_CompactDual n Q f)
    (p : ℤ) : finrank ℂ (G p) + finrank ℂ ((Q.baseChange ℂ).orthogonal (G p)) =
      finrank ℂ (ℂ ⊗[ℚ] V) := by
  rw [LinearMap.BilinForm.finrank_orthogonal (PeriodDomainGeometryGeo_nondegenerate_of_mem hG.1)]
  have := Submodule.finrank_le (G p)
  omega

theorem PeriodDomainGeometryGeo_obl_apply {G : d1b_Flag V} (hG : G ∈ d1b_CompactDual n Q f)
    {p : ℤ} (hu : IsUnit (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G p)))) (x : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_obl Q G p (d1b_euclid V x) =
      d1b_euclid V ((G p).projection _
        ((PeriodDomainGeometryGeo_isCompl_iff_hodgeOp Q (G p)
          (PeriodDomainGeometryGeo_dim_orth hG p)).mpr hu) x) := by
  rw [PeriodDomainGeometryGeo_obl, ← PeriodDomainGeometryGeo_theta_hodgeProjection,
    PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply]

/-- On a Hodge piece of a flag satisfying the Hodge conditions, the assembled Weil operator is
`i^{2r-n}`. -/
theorem PeriodDomainGeometryGeo_weilE_apply_piece {G : d1b_Flag V}
    (hG : G ∈ d1b_CompactDual n Q f) {a c : ℤ} (ha : G a = ⊤) (hc : G c = ⊥)
    (hu : ∀ p ∈ Finset.Icc a (c + 1), IsUnit (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G p))))
    {r : ℤ} {x : ℂ ⊗[ℚ] V} (hx : x ∈ d1_hodgePiece n G (r, n - r)) :
    PeriodDomainGeometryGeo_weilE n Q a c G (d1b_euclid V x) = d1b_euclid V (Iexp (2 * r - n) • x) := by
  classical
  have hx' : x ∈ G r ⊓ (G (n - r)).map (sigmaQ V) := by
    change x ∈ if r + (n - r) = n then G r ⊓ (G (n - r)).map (sigmaQ V) else ⊥ at hx
    rwa [if_pos (by omega)] at hx
  have hnd := PeriodDomainGeometryGeo_nondegenerate_of_mem hG.1
  -- the piece vanishes outside `[a, c)`
  by_cases hr : a ≤ r ∧ r < c
  swap
  · have hx0 : x = 0 := by
      rcases not_and_or.mp hr with hr | hr
      · have h1 : G (n - a + 1) = ⊥ := by
          rw [← PeriodDomainGeometryGeo_orth_eq hG a, ha]
          exact LinearMap.BilinForm.orthogonal_top_eq_bot hnd
        have h2 : G (n - r) = ⊥ := eq_bot_iff.mpr (h1 ▸ hG.1.antitone (by omega))
        have h3 : x ∈ (G (n - r)).map (sigmaQ V) := hx'.2
        rw [h2, Submodule.map_bot] at h3
        exact (Submodule.mem_bot ℂ).mp h3
      · have h2 : G r = ⊥ := eq_bot_iff.mpr (hc ▸ hG.1.antitone (by omega))
        have h3 : x ∈ G r := hx'.1
        rw [h2] at h3
        exact (Submodule.mem_bot ℂ).mp h3
    subst hx0
    simp
  have hEp : ∀ p ∈ Finset.Icc a (c + 1), PeriodDomainGeometryGeo_obl Q G p (d1b_euclid V x) =
      if p ≤ r then d1b_euclid V x else 0 := by
    intro p hp
    rw [PeriodDomainGeometryGeo_obl_apply hG (hu p hp)]
    split_ifs with hpr
    · rw [Submodule.projection_apply_of_mem_left _ (hG.1.antitone hpr hx'.1)]
    · rw [Submodule.projection_apply_of_mem_right, map_zero]
      rw [PeriodDomainGeometryGeo_orth_eq hG p]
      exact Submodule.map_mono (hG.1.antitone (by omega)) hx'.2
  simp only [PeriodDomainGeometryGeo_weilE, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]
  rw [Finset.sum_eq_single r]
  · rw [hEp r (by simp; omega), hEp (r + 1) (by simp; omega), if_pos le_rfl, if_neg (by omega),
      sub_zero, map_smul]
  · intro p hp hpr
    rw [hEp p (by simp at hp ⊢; omega), hEp (p + 1) (by simp at hp ⊢; omega)]
    split_ifs <;> first | omega | simp
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨hr.1, hr.2.le⟩) h

/-- At a point of the period domain the assembled Weil operator is the Weil operator. -/
theorem PeriodDomainGeometryGeo_weilE_eq {G : d1b_Flag V} (hD : G ∈ d1_PeriodDomain n Q f)
    (hG : G ∈ d1b_CompactDual n Q f) {a c : ℤ} (ha : G a = ⊤) (hc : G c = ⊥)
    (hu : ∀ p ∈ Finset.Icc a (c + 1), IsUnit (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G p))))
    (x : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_weilE n Q a c G (d1b_euclid V x) = d1b_euclid V (d1b_weil n G x) := by
  classical
  have hint := d1_hodgePiece_isInternal hD.1.hodge
  have hx : x ∈ ⨆ i, d1_hodgePiece n G i := by rw [hint.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (d1_hodgePiece n G)
    (motive := fun y ↦ PeriodDomainGeometryGeo_weilE n Q a c G (d1b_euclid V y) =
      d1b_euclid V (d1b_weil n G y)) hx ?_ ?_ ?_
  · rintro ⟨r, s⟩ y hy
    by_cases hrs : r + s = n
    · have hs : s = n - r := by omega
      subst hs
      rw [PeriodDomainGeometryGeo_weilE_apply_piece hG ha hc hu hy,
        PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hD r hy]
    · have : y = 0 := by
        rw [d1_hodgePiece_supported n G _ hrs] at hy
        exact (Submodule.mem_bot ℂ).mp hy
      subst this
      simp
  · simp
  · intro y z hy hz
    simp only [map_add, hy, hz]

end Weil

section Open

variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)

/-- The Hodge norm assembled from the projections along the conjugate steps.
Source: Griffiths, Amer. J. Math. 90 (1968), §2; Schmid, Invent. Math. 22 (1973), §1. -/
def PeriodDomainGeometryGeo_KE (a c : ℤ) (G : d1b_Flag V) (v : EV) : ℝ :=
  (PeriodDomainGeometryGeo_euclidForm Q (PeriodDomainGeometryGeo_weilE n Q a c G v)
    (PeriodDomainGeometryGeo_sigmaE v)).re

example (G : d1b_Flag V) (v : EV) : ℝ := PeriodDomainGeometryGeo_KE n Q 0 0 G v

theorem PeriodDomainGeometryGeo_KE_smul (a c : ℤ) (G : d1b_Flag V) (t : ℝ) (v : EV) :
    PeriodDomainGeometryGeo_KE n Q a c G ((t : ℂ) • v) = t ^ 2 * PeriodDomainGeometryGeo_KE n Q a c G v := by
  have hs : PeriodDomainGeometryGeo_sigmaE ((t : ℂ) • v) = (t : ℂ) • PeriodDomainGeometryGeo_sigmaE v := by
    rw [Complex.coe_smul, Complex.coe_smul, map_smul]
  simp only [PeriodDomainGeometryGeo_KE, map_smul, hs, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, show (t : ℂ) * (t : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul]

/-- **The period domain is open in the compact dual.** -/
theorem PeriodDomainGeometryGeo_isOpen_periodDomain :
    IsOpen {G : d1b_CompactDual n Q f | (G : d1b_Flag V) ∈ d1_PeriodDomain n Q f} := by
  rw [isOpen_iff_mem_nhds]
  rintro G₀ hD₀
  obtain ⟨a, ha⟩ := G₀.2.1.exhaustive
  obtain ⟨c, hc⟩ := G₀.2.1.separated
  have hnd := PeriodDomainGeometryGeo_nondegenerate_of_mem G₀.2.1
  have hwin : ∀ G : d1b_CompactDual n Q f, (G : d1b_Flag V) a = ⊤ ∧ (G : d1b_Flag V) c = ⊥ :=
    fun G ↦ ⟨PeriodDomainGeometryGeo_eq_top_of_le G₀.2 G.2 ha le_rfl,
      PeriodDomainGeometryGeo_eq_bot_of_le G₀.2 G.2 hc le_rfl⟩
  set N₁ : Set (d1b_CompactDual n Q f) := {G | ∀ p ∈ Finset.Icc a (c + 1),
    IsUnit (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj ((G : d1b_Flag V) p)))}
  have hN₁ : IsOpen N₁ := by
    have : N₁ = ⋂ p ∈ Finset.Icc a (c + 1), (fun G : d1b_CompactDual n Q f ↦
        PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj ((G : d1b_Flag V) p))) ⁻¹'
          {T : EV →L[ℂ] EV | IsUnit T} := by
      ext G; simp [N₁]
    rw [this]
    exact isOpen_biInter_finset fun p _ ↦
      PeriodDomainGeometryGeo_isOpen_isUnit.preimage ((PeriodDomainGeometryGeo_continuous_hodgeOp Q).comp
        ((PeriodDomainGeometryGeo_continuous_proj p).comp continuous_subtype_val))
  have hunitG : ∀ G : d1b_CompactDual n Q f, ∀ p,
      IsCompl ((G : d1b_Flag V) p) (((G : d1b_Flag V) (n - p + 1)).map (sigmaQ V)) →
      IsUnit (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj ((G : d1b_Flag V) p))) := by
    intro G p h
    refine (PeriodDomainGeometryGeo_isCompl_iff_hodgeOp Q _
      (PeriodDomainGeometryGeo_dim_orth G.2 p)).mp ?_
    rwa [PeriodDomainGeometryGeo_orth_eq G.2 p]
  have hG₀N₁ : G₀ ∈ N₁ := fun p _ ↦ hunitG G₀ p (hD₀.1.hodge.isCompl p)
  -- the Hodge conditions on `N₁`
  have hcompl : ∀ G ∈ N₁, ∀ p,
      IsCompl ((G : d1b_Flag V) p) (((G : d1b_Flag V) (n - p + 1)).map (sigmaQ V)) := by
    intro G hG p
    by_cases hp : p ∈ Finset.Icc a (c + 1)
    · have := (PeriodDomainGeometryGeo_isCompl_iff_hodgeOp Q _
        (PeriodDomainGeometryGeo_dim_orth G.2 p)).mpr (hG p hp)
      rwa [PeriodDomainGeometryGeo_orth_eq G.2 p] at this
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hp
      rcases hp with hp | hp
      · have h1 : (G : d1b_Flag V) p = ⊤ := PeriodDomainGeometryGeo_eq_top_of_le G₀.2 G.2 ha hp.le
        have h2 : (G : d1b_Flag V) (n - p + 1) = ⊥ := by
          rw [← PeriodDomainGeometryGeo_orth_eq G.2 p, h1]
          exact LinearMap.BilinForm.orthogonal_top_eq_bot hnd
        rw [h1, h2, Submodule.map_bot]
        exact isCompl_top_bot
      · have h1 : (G : d1b_Flag V) p = ⊥ :=
          PeriodDomainGeometryGeo_eq_bot_of_le G₀.2 G.2 hc (by omega)
        have h2 : (G : d1b_Flag V) (n - p + 1) = ⊤ := by
          rw [← PeriodDomainGeometryGeo_orth_eq G.2 p, h1, LinearMap.BilinForm.orthogonal_bot]
        rw [h1, h2, d1_map_sigmaQ_top]
        exact isCompl_bot_top
  -- continuity of the assembled Hodge norm
  have hcont : ∀ G ∈ N₁, ∀ v : EV, ContinuousAt
      (fun z : d1b_CompactDual n Q f × EV ↦ PeriodDomainGeometryGeo_KE n Q a c (z.1 : d1b_Flag V) z.2)
      (G, v) := by
    intro G hG v
    have hobl : ∀ p ∈ Finset.Icc a (c + 1), ContinuousAt
        (fun z : d1b_CompactDual n Q f × EV ↦ PeriodDomainGeometryGeo_obl Q (z.1 : d1b_Flag V) p)
        (G, v) := by
      intro p hp
      obtain ⟨u, hu⟩ := hG p hp
      have hP : Continuous fun z : d1b_CompactDual n Q f × EV ↦ d1b_proj ((z.1 : d1b_Flag V) p) :=
        ((PeriodDomainGeometryGeo_continuous_proj p).comp continuous_subtype_val).comp continuous_fst
      have hM : ContinuousAt (fun z : d1b_CompactDual n Q f × EV ↦
          PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj ((z.1 : d1b_Flag V) p))) (G, v) :=
        ((PeriodDomainGeometryGeo_continuous_hodgeOp Q).comp hP).continuousAt
      have hI : ContinuousAt (fun z : d1b_CompactDual n Q f × EV ↦
          Ring.inverse (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj ((z.1 : d1b_Flag V) p)))) (G, v) :=
        ContinuousAt.comp_of_eq (PeriodDomainGeometryGeo_continuousAt_inverse u) hM hu.symm
      exact (hI.mul hP.continuousAt).mul continuousAt_const
    have hW : ContinuousAt (fun z : d1b_CompactDual n Q f × EV ↦
        PeriodDomainGeometryGeo_weilE n Q a c (z.1 : d1b_Flag V)) (G, v) := by
      unfold PeriodDomainGeometryGeo_weilE
      refine tendsto_finsetSum _ fun p hp ↦ Filter.Tendsto.const_smul
        ((hobl p ?_).sub (hobl (p + 1) ?_)) (Iexp (2 * p - n))
      · simp only [Finset.mem_Icc] at hp ⊢; omega
      · simp only [Finset.mem_Icc] at hp ⊢; omega
    unfold PeriodDomainGeometryGeo_KE
    exact Complex.continuous_re.continuousAt.comp
      ((((PeriodDomainGeometryGeo_contForm (PeriodDomainGeometryGeo_euclidForm Q)).continuous.continuousAt.comp
        (hW.clm_apply continuousAt_snd))).clm_apply
        (PeriodDomainGeometryGeo_continuous_sigmaE.continuousAt.comp continuousAt_snd))
  -- positivity at `G₀`
  have hpos₀ : ∀ v : EV, v ≠ 0 → 0 < PeriodDomainGeometryGeo_KE n Q a c (G₀ : d1b_Flag V) v := by
    intro v hv
    have := PeriodDomainGeometryGeo_hodgeNormSq_pos n Q f hD₀
      (x := (d1b_euclid V).symm v) (by simpa using (d1b_euclid V).symm.injective.ne hv)
    have heq : PeriodDomainGeometryGeo_KE n Q a c (G₀ : d1b_Flag V) v =
        d1b_hodgeNormSq n Q (G₀ : d1b_Flag V) ((d1b_euclid V).symm v) := by
      unfold PeriodDomainGeometryGeo_KE
      conv_lhs => rw [← LinearEquiv.apply_symm_apply (d1b_euclid V) v]
      rw [PeriodDomainGeometryGeo_weilE_eq hD₀ G₀.2 ha hc hG₀N₁]
      simp only [PeriodDomainGeometryGeo_euclidForm, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, PeriodDomainGeometryGeo_sigmaE, LinearMap.coe_mk,
        AddHom.coe_mk, d1b_hodgeNormSq, d1b_hodgeForm]
    rw [heq]; exact this
  -- the tube lemma
  have hev : ∀ᶠ G : d1b_CompactDual n Q f in 𝓝 G₀, ∀ v ∈ Metric.sphere (0 : EV) 1,
      0 < PeriodDomainGeometryGeo_KE n Q a c (G : d1b_Flag V) v := by
    refine (isCompact_sphere (0 : EV) 1).eventually_forall_of_forall_eventually fun v hv ↦ ?_
    have hv0 : v ≠ 0 := by
      intro h; rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at hv; exact zero_ne_one hv
    exact (hcont G₀ hG₀N₁ v).eventually (lt_mem_nhds (hpos₀ v hv0))
  filter_upwards [hev, hN₁.mem_nhds hG₀N₁] with G hGpos hGN
  refine ⟨⟨⟨G.2.1.antitone, G.2.1.exhaustive, G.2.1.separated, hcompl G hGN⟩,
    hD₀.1.nondegenerate, hD₀.1.symm, fun p x hx y hy ↦ ?_, fun p q hpq x hx hx0 ↦ ?_⟩, G.2.2⟩
  · rw [← PeriodDomainGeometryGeo_orth_eq G.2 p] at hy
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hy) x hx
  · obtain ⟨hGa, hGc⟩ := hwin G
    have hq : q = n - p := by omega
    subst hq
    set v := d1b_euclid V x
    have hv0 : v ≠ 0 := by simpa [v] using hx0
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hKv : PeriodDomainGeometryGeo_KE n Q a c (G : d1b_Flag V) v =
        (Iexp (p - (n - p)) * Q.baseChange ℂ x (sigmaQ V x)).re := by
      unfold PeriodDomainGeometryGeo_KE
      rw [PeriodDomainGeometryGeo_weilE_apply_piece G.2 hGa hGc hGN hx]
      simp only [PeriodDomainGeometryGeo_euclidForm, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, PeriodDomainGeometryGeo_sigmaE, LinearMap.coe_mk,
        AddHom.coe_mk, v, map_smul, LinearMap.smul_apply, smul_eq_mul]
      congr 3
      ring
    have hu : (((‖v‖⁻¹ : ℝ) : ℂ) • v) ∈ Metric.sphere (0 : EV) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ hnv.ne']
    have h1 := hGpos _ hu
    rw [PeriodDomainGeometryGeo_KE_smul] at h1
    rw [← hKv]
    have : 0 < (‖v‖⁻¹) ^ 2 := by positivity
    exact pos_of_mul_pos_right h1 this.le

end Open

end HodgeLean.Foundations.Program
