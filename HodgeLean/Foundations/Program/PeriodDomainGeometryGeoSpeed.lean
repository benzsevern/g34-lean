module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoHor

@[expose] public section

/-!
# Regularity of the speed of a holomorphic map

The chart centred at a point `G` of the period domain, evaluated at a nearby point `G'`, is given
by a formula in the orthogonal projections onto the steps of `G` and `G'`: the projection onto
`G'^r` along `σ(G^r)^⊥ = ker(P_{G^r} R)` is `S⁻¹ P' R† P R` with `S = P' R† P R P' + 1 - P'`.
Along a holomorphic map all ingredients are real-analytic, so the squared speed is.
-/

noncomputable section

open Module Set Topology
open scoped TensorProduct ComplexConjugate InnerProductSpace ContDiff

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section SForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The operator `S = P' R† P R P' + 1 - P'`.
Source: Kato, *Perturbation Theory for Linear Operators*, §I.4.6 (pairs of projections). -/
def PeriodDomainGeometryGeo_sOp (R P P' : E →L[ℂ] E) : E →L[ℂ] E :=
  P' * star R * P * R * P' + (1 - P')

example (R P P' : E →L[ℂ] E) : E →L[ℂ] E := PeriodDomainGeometryGeo_sOp R P P'

/-- **Projections along `ker(P R)`.** If `U' ⊕ ker(P_W R) = E`, the projection onto `U'` along
`ker(P_W R)` is `S⁻¹ P' R† P R`. -/
theorem PeriodDomainGeometryGeo_projection_eq_sOp {U' W : Submodule ℂ E} (R : E →L[ℂ] E)
    (hR : Function.Surjective R)
    (h : IsCompl U' (LinearMap.ker ((W.starProjection * R : E →L[ℂ] E) : E →ₗ[ℂ] E)))
    (hu : IsUnit (PeriodDomainGeometryGeo_sOp R W.starProjection U'.starProjection)) (x : E) :
    U'.projection _ h x = Ring.inverse (PeriodDomainGeometryGeo_sOp R W.starProjection
      U'.starProjection) (U'.starProjection (star R (W.starProjection (R x)))) := by
  set P := W.starProjection
  set P' := U'.starProjection
  set S := PeriodDomainGeometryGeo_sOp R P P'
  obtain ⟨u, hu⟩ := hu
  have hP : ∀ z, P (P z) = P z := fun z ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ z)
  have hP' : ∀ z, P' (P' z) = P' z := fun z ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ z)
  set y := Ring.inverse S (P' (star R (P (R x))))
  have hy : S y = P' (star R (P (R x))) := by
    simp only [y, ← hu, Ring.inverse_unit]
    rw [← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply]
  -- `y` lies in `U'`
  have h2 : S y - P' (S y) = y - P' y := by
    simp only [S, PeriodDomainGeometryGeo_sOp, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      map_add, map_sub, hP']
    abel
  rw [hy, hP', sub_self] at h2
  have hyU : P' y = y := (sub_eq_zero.mp h2.symm).symm
  have hyU' : y ∈ U' := Submodule.starProjection_eq_self_iff.mp hyU
  -- `P R (x - y) = 0`
  have h1 : P' (S y) = P' (star R (P (R (P' y)))) := by
    simp only [S, PeriodDomainGeometryGeo_sOp, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      map_add, map_sub, hP', sub_self, add_zero]
  rw [hy, hP', hyU] at h1
  set v := P (R (x - y))
  have hv : P' (star R v) = 0 := by
    simp only [v, map_sub, h1, sub_self]
  have hvW : v ∈ W := Submodule.starProjection_apply_mem _ _
  -- `v` is orthogonal to `P R U' = W`
  have hvperp : ∀ u ∈ U', ⟪v, P (R u)⟫_ℂ = 0 := by
    intro u hu
    have hu' : P' u = u := Submodule.starProjection_eq_self_iff.mpr hu
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hvW,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← hu',
      ← Submodule.inner_starProjection_left_eq_right, hv, inner_zero_left]
  -- `P R` maps `U'` onto `W`
  have hdimK := Submodule.finrank_add_eq_of_isCompl h
  have hsurj : ∀ w ∈ W, ∃ u ∈ U', P (R u) = w := by
    have hinj : ∀ u ∈ U', P (R u) = 0 → u = 0 := by
      intro u hu h0
      have : u ∈ LinearMap.ker ((P * R : E →L[ℂ] E) : E →ₗ[ℂ] E) := h0
      exact (Submodule.disjoint_def.mp h.disjoint) u hu this
    -- dimension count
    set Lmap : U' →ₗ[ℂ] W := ((P * R : E →L[ℂ] E) : E →ₗ[ℂ] E).restrict (p := U') (q := W)
      (fun u _ ↦ Submodule.starProjection_apply_mem _ _)
    have hLinj : Function.Injective Lmap := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨u, hu⟩ hL
      have : P (R u) = 0 := congrArg Subtype.val hL
      simp [hinj u hu this]
    have hrank : finrank ℂ U' = finrank ℂ W := by
      have hk := LinearMap.finrank_range_add_finrank_ker ((P * R : E →L[ℂ] E) : E →ₗ[ℂ] E)
      have hrange : LinearMap.range ((P * R : E →L[ℂ] E) : E →ₗ[ℂ] E) = W := by
        apply le_antisymm
        · rintro _ ⟨z, rfl⟩; exact Submodule.starProjection_apply_mem _ _
        · intro w hw
          obtain ⟨z, hz⟩ := hR w
          refine ⟨z, ?_⟩
          change P (R z) = w
          rw [hz]; exact Submodule.starProjection_eq_self_iff.mpr hw
      rw [hrange] at hk
      omega
    have hLsurj : Function.Surjective Lmap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hLinj
    intro w hw
    obtain ⟨⟨u, hu⟩, hLu⟩ := hLsurj ⟨w, hw⟩
    exact ⟨u, hu, congrArg Subtype.val hLu⟩
  have hv0 : v = 0 := by
    obtain ⟨u, hu, hPu⟩ := hsurj v hvW
    have := hvperp u hu
    rw [hPu, inner_self_eq_zero] at this
    exact this
  have hxy : x - y ∈ LinearMap.ker ((P * R : E →L[ℂ] E) : E →ₗ[ℂ] E) := hv0
  have hdec : x = y + (x - y) := by abel
  conv_lhs => rw [hdec]
  rw [map_add, Submodule.projection_apply_of_mem_left h hyU',
    Submodule.projection_apply_of_mem_right h hxy, add_zero]

theorem PeriodDomainGeometryGeo_isUnit_sOp {U' W : Submodule ℂ E} (R : E →L[ℂ] E)
    (h : IsCompl U' (LinearMap.ker ((W.starProjection * R : E →L[ℂ] E) : E →ₗ[ℂ] E))) :
    IsUnit (PeriodDomainGeometryGeo_sOp R W.starProjection U'.starProjection) := by
  set P := W.starProjection
  set P' := U'.starProjection
  set S := PeriodDomainGeometryGeo_sOp R P P'
  have hP : ∀ z, P (P z) = P z := fun z ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ z)
  have hP' : ∀ z, P' (P' z) = P' z := fun z ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ z)
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h2 : S y - P' (S y) = y - P' y := by
      simp only [S, PeriodDomainGeometryGeo_sOp, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply, map_add, map_sub, hP']
      abel
    rw [hy, map_zero, sub_zero] at h2
    have hyU : P' y = y := (sub_eq_zero.mp h2.symm).symm
    have h1 : P' (S y) = P' (star R (P (R (P' y)))) := by
      simp only [S, PeriodDomainGeometryGeo_sOp, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply, map_add, map_sub, hP', sub_self, add_zero]
    rw [hy, map_zero, hyU] at h1
    have hzero : ⟪P (R y), P (R y)⟫_ℂ = 0 := by
      have : ⟪P' (star R (P (R y))), y⟫_ℂ = ⟪P (R y), P (R y)⟫_ℂ := by
        rw [Submodule.inner_starProjection_left_eq_right, hyU, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left, Submodule.inner_starProjection_left_eq_right]
        conv_rhs => rw [Submodule.inner_starProjection_left_eq_right, hP]
      rw [← this, ← h1, inner_zero_left]
    rw [inner_self_eq_zero] at hzero
    have hyK : y ∈ LinearMap.ker ((P * R : E →L[ℂ] E) : E →ₗ[ℂ] E) := hzero
    exact (Submodule.disjoint_def.mp h.disjoint) y
      (Submodule.starProjection_eq_self_iff.mp hyU) hyK
  exact ⟨hinj, LinearMap.injective_iff_surjective (f := (S : E →ₗ[ℂ] E)) |>.mp hinj⟩

end SForm

section RealCalc

variable {E F G X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
theorem PeriodDomainGeometryGeo_isBoundedBilinear_comp :
    IsBoundedBilinearMap ℝ (fun p : (F →L[ℂ] G) × (E →L[ℂ] F) ↦ p.1.comp p.2) where
  add_left _ _ _ := ContinuousLinearMap.add_comp _ _ _
  smul_left c f g := by ext; simp
  add_right _ _ _ := ContinuousLinearMap.comp_add _ _ _
  smul_right c f g := by ext; simp
  bound := ⟨1, one_pos, fun f g ↦ by simpa using ContinuousLinearMap.opNorm_comp_le f g⟩

theorem PeriodDomainGeometryGeo_contDiffAt_comp {n : WithTop ℕ∞} {a : X → F →L[ℂ] G}
    {b : X → E →L[ℂ] F} {x : X} (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y ↦ (a y).comp (b y)) x :=
  ContDiffAt.comp (g := fun p : (F →L[ℂ] G) × (E →L[ℂ] F) ↦ p.1.comp p.2) x
    PeriodDomainGeometryGeo_isBoundedBilinear_comp.contDiff.contDiffAt (ha.prodMk hb)

theorem PeriodDomainGeometryGeo_contDiffAt_inverse {n : WithTop ℕ∞} {a : X → E →L[ℂ] E} {x : X}
    (ha : ContDiffAt ℝ n a x) (hu : IsUnit (a x)) :
    ContDiffAt ℝ n (fun y ↦ Ring.inverse (a y)) x := by
  obtain ⟨u, hu⟩ := hu
  have h := (contDiffAt_ringInverse ℂ (n := n) u).restrict_scalars ℝ
  rw [hu] at h
  exact h.comp x ha

/-- The adjoint as a real-linear continuous map.
Source: Reed--Simon, *Functional Analysis* I, §VI.2 (adjoints). -/
def PeriodDomainGeometryGeo_adjointR : (E →L[ℂ] F) →L[ℝ] (F →L[ℂ] E) :=
  { toFun := fun A ↦ ContinuousLinearMap.adjoint A
    map_add' := fun A B ↦ by simp
    map_smul' := fun r A ↦ by
      rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), LinearIsometryEquiv.map_smulₛₗ,
        RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_smul]
    cont := (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := F)).continuous }

example : (E →L[ℂ] F) →L[ℝ] (F →L[ℂ] E) := PeriodDomainGeometryGeo_adjointR

theorem PeriodDomainGeometryGeo_contDiffAt_adjoint {n : WithTop ℕ∞} {a : X → E →L[ℂ] F} {x : X}
    (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y ↦ ContinuousLinearMap.adjoint (a y)) x := by
  have h := ((PeriodDomainGeometryGeo_adjointR (E := E) (F := F)).contDiff (n := n)).contDiffAt
    (x := a x)
  exact h.comp x ha

end RealCalc

section FrameCalc

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

theorem PeriodDomainGeometryGeo_isUnit_gramOp {F : X →L[ℂ] E} (hF : Function.Injective F) :
    IsUnit ((ContinuousLinearMap.adjoint F).comp F) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective ((ContinuousLinearMap.adjoint F).comp F) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h : ⟪F x, F x⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have : (ContinuousLinearMap.adjoint F) (F x) = 0 := hx
      rw [this, inner_zero_right]
    rw [inner_self_eq_zero] at h
    exact hF (h.trans (map_zero F).symm)
  exact ⟨hinj, LinearMap.injective_iff_surjective
    (f := (((ContinuousLinearMap.adjoint F).comp F : X →L[ℂ] X) : X →ₗ[ℂ] X)) |>.mp hinj⟩

/-- The orthogonal projection onto the range of an injective operator. -/
theorem PeriodDomainGeometryGeo_starProjection_range_frame {F : X →L[ℂ] E}
    (hF : Function.Injective F) :
    (LinearMap.range (F : X →ₗ[ℂ] E)).starProjection =
      F.comp ((Ring.inverse ((ContinuousLinearMap.adjoint F).comp F)).comp
        (ContinuousLinearMap.adjoint F)) := by
  obtain ⟨u, hu⟩ := PeriodDomainGeometryGeo_isUnit_gramOp hF
  have hinv : ((ContinuousLinearMap.adjoint F).comp F).comp
      (Ring.inverse ((ContinuousLinearMap.adjoint F).comp F)) = 1 := by
    rw [← hu, Ring.inverse_unit]; exact u.mul_inv
  refine ContinuousLinearMap.ext fun v ↦ ?_
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨_, rfl⟩
  · rintro _ ⟨c, rfl⟩
    change ⟪_, F c⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub]
    have : (ContinuousLinearMap.adjoint F) (F.comp ((Ring.inverse
        ((ContinuousLinearMap.adjoint F).comp F)).comp (ContinuousLinearMap.adjoint F)) v) =
        (ContinuousLinearMap.adjoint F) v := by
      have := congrArg (fun T : X →L[ℂ] X ↦ T ((ContinuousLinearMap.adjoint F) v)) hinv
      simpa using this
    rw [this, sub_self, inner_zero_left]

/-- The derivative at the centre of the projection onto the range of a frame along `ker Λ`. -/
theorem PeriodDomainGeometryGeo_hasDerivAt_frameProj {F : ℂ → X →L[ℂ] E} {F' : X →L[ℂ] E}
    {z : ℂ} (hF : HasDerivAt F F' z) (Λ : E →L[ℂ] X) (hΛF : Λ.comp (F z) = 1) :
    HasDerivAt (fun w ↦ (F w).comp ((Ring.inverse (Λ.comp (F w))).comp Λ))
      ((1 - (F z).comp Λ).comp (F'.comp Λ)) z := by
  have hM : HasDerivAt (fun w ↦ Λ.comp (F w)) (Λ.comp F') z := by
    have := (hasDerivAt_const z Λ).clm_comp hF
    simpa using this
  have hI : HasDerivAt (fun w ↦ Ring.inverse (Λ.comp (F w))) (-(Λ.comp F')) z := by
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : (X →L[ℂ] X)ˣ)
    rw [Units.val_one, ← hΛF] at h1
    have := h1.comp_hasDerivAt z hM
    simp only [inv_one, Units.val_one, ContinuousLinearMap.mulLeftRight_apply, one_mul,
      mul_one] at this
    exact this
  have hIL := hI.clm_comp (hasDerivAt_const z Λ)
  have h := hF.clm_comp hIL
  convert h using 1
  have hinv : Ring.inverse (Λ.comp (F z)) = 1 := by rw [hΛF, Ring.inverse_one]
  rw [hinv]
  ext v
  simp [sub_eq_add_neg]

end FrameCalc

section LogDeriv

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

/-- The derivative of the logarithm polynomial at the identity is the identity. -/
theorem PeriodDomainGeometryGeo_hasDerivAt_logPoly {A : ℂ → EV →L[ℂ] EV} {A' : EV →L[ℂ] EV}
    {z : ℂ} (hA : HasDerivAt A A' z) (h1 : A z = 1) :
    HasDerivAt (fun w ↦ PeriodDomainGeometryGeo_logPoly (A w)) A' z := by
  rcases Nat.eq_zero_or_pos (finrank ℂ (ℂ ⊗[ℚ] V)) with hd0 | hdpos
  · have : Subsingleton (EV →L[ℂ] EV) := by
      have : Subsingleton EV := by
        have : IsEmpty (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) := by rw [hd0]; infer_instance
        infer_instance
      infer_instance
    have h0 : ∀ T : EV →L[ℂ] EV, T = 0 := fun T ↦ Subsingleton.elim _ _
    rw [h0 A']
    have : (fun w ↦ PeriodDomainGeometryGeo_logPoly (A w)) = fun _ ↦ 0 := funext fun _ ↦ h0 _
    rw [this]
    exact hasDerivAt_const z 0
  set Qp : (EV →L[ℂ] EV) → (EV →L[ℂ] EV) := fun T ↦
    ∑ j ∈ Finset.range (finrank ℂ (ℂ ⊗[ℚ] V)), ((-1 : ℂ) ^ j / (j + 1)) • (T - 1) ^ j
  have hfac : ∀ T, PeriodDomainGeometryGeo_logPoly T = (T - 1) * Qp T := by
    intro T
    simp only [PeriodDomainGeometryGeo_logPoly, Qp, Finset.mul_sum, mul_smul_comm, ← pow_succ']
  have hQd : DifferentiableAt ℂ (fun w ↦ Qp (A w)) z :=
    DifferentiableAt.fun_sum fun j _ ↦
      DifferentiableAt.const_smul (c := ((-1 : ℂ) ^ j / (j + 1)))
        ((hA.differentiableAt.sub (differentiableAt_const (1 : EV →L[ℂ] EV))).pow j)
  have hQ1 : Qp 1 = 1 := by
    simp only [Qp, sub_self]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by rw [zero_pow hj, smul_zero])
      (fun h ↦ absurd (Finset.mem_range.mpr hdpos) h)]
    simp
  have h := (hA.sub (hasDerivAt_const z (1 : EV →L[ℂ] EV))).mul hQd.hasDerivAt
  simp only [Pi.sub_apply, h1, sub_self, zero_mul, add_zero, sub_zero, hQ1, mul_one] at h
  have hfun : (fun w ↦ PeriodDomainGeometryGeo_logPoly (A w)) =
      (fun w ↦ A w - 1) * fun w ↦ Qp (A w) := funext fun w ↦ hfac (A w)
  rw [hfun]
  exact h

end LogDeriv

section Frames

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

/-- **Holomorphic frames** of a step of a holomorphic family, as operators from a coefficient
space. -/
theorem PeriodDomainGeometryGeo_frame_data (Φ : ℂ → d1b_Flag V) {U : Set ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) {r : ℤ} (hfam : d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z r) U) :
    ∃ (m : ℕ) (W : Set ℂ) (F : ℂ → EuclideanSpace ℂ (Fin m) →L[ℂ] EV), IsOpen W ∧ z₀ ∈ W ∧
      W ⊆ U ∧ ContDiffOn ℂ ω F W ∧ (∀ z ∈ W, Function.Injective (F z)) ∧
      ∀ z ∈ W, LinearMap.range (F z : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) =
        (Φ z r).map (d1b_euclid V).toLinearMap := by
  obtain ⟨W, hW, hz₀W, hWU, m, s, hs, hspan⟩ := hfam z₀ hz₀
  set vec : ℂ → Fin m → EV := fun z i ↦ d1b_euclid V (s i z)
  have he : ∀ x, d1b_euclid V x = (WithLp.linearEquiv 2 ℂ _).symm (d1_coord (ℂ ⊗[ℚ] V) x) :=
    fun _ ↦ rfl
  have hvec : ContDiffOn ℂ ω vec W := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    have h1 : ContDiffOn ℂ ω (d1_coord (ℂ ⊗[ℚ] V) ∘ s i) W := by
      have := hs i
      rw [d1_IsHolomorphicOn, contMDiffOn_iff_contDiffOn] at this
      exact this
    have h2 := (LinearMap.toContinuousLinearMap
      ((WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ)).symm.toLinearMap)).contDiff.comp_contDiffOn
      h1
    simpa [Function.comp_def, vec, he] using h2
  set F : ℂ → (EuclideanSpace ℂ (Fin m) →L[ℂ] EV) := fun z ↦ PeriodDomainGeometryGeo_frameOp (vec z)
  have hFapp : ∀ z c, F z c = d1b_euclid V (∑ i, c i • s i z) := fun z c ↦ by
    simp [F, PeriodDomainGeometryGeo_frameOp_apply, vec, map_sum, map_smul]
  refine ⟨m, W, F, hW, hz₀W, hWU, PeriodDomainGeometryGeo_frameOp.contDiff.comp_contDiffOn hvec,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hFapp, map_eq_zero_iff _ (d1b_euclid V).injective] at hc
    have := Fintype.linearIndependent_iff.mp (hspan z hz).1 (fun i ↦ c i) hc
    ext i
    simpa using this i
  · have hsp := (hspan z hz).2
    simp only at hsp
    rw [← hsp]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine ⟨∑ i, c i • s i z, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), (hFapp z c).symm⟩
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨EuclideanSpace.single i 1, ?_⟩
      change F z (EuclideanSpace.single i 1) = _
      rw [hFapp]
      have hsum : ∑ j, (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin m)) j • s j z =
          s i z := by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
        simp
      rw [hsum]
      rfl

/-- The left inverse `(F† F)⁻¹ F†` of an injective operator.
Source: Ben-Israel--Greville, *Generalized Inverses*, ch. 1 (left inverses of injective operators). -/
def PeriodDomainGeometryGeo_leftInv {m : ℕ} (F : EuclideanSpace ℂ (Fin m) →L[ℂ] EV) :
    EV →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (Ring.inverse ((ContinuousLinearMap.adjoint F).comp F)).comp (ContinuousLinearMap.adjoint F)

example (F : EuclideanSpace ℂ (Fin 1) →L[ℂ] EV) : EV →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
  PeriodDomainGeometryGeo_leftInv F

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryGeo_leftInv_comp {m : ℕ} {F : EuclideanSpace ℂ (Fin m) →L[ℂ] EV}
    (hF : Function.Injective F) : (PeriodDomainGeometryGeo_leftInv F).comp F = 1 := by
  obtain ⟨u, hu⟩ := PeriodDomainGeometryGeo_isUnit_gramOp hF
  rw [PeriodDomainGeometryGeo_leftInv, ContinuousLinearMap.comp_assoc, ← hu, Ring.inverse_unit]
  exact u.inv_mul

/-- The facts about one step of a point of the period domain read through a frame. -/
theorem PeriodDomainGeometryGeo_step_facts {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (r : ℤ) {m : ℕ} {F : EuclideanSpace ℂ (Fin m) →L[ℂ] EV} (hF : Function.Injective F)
    (hrange : LinearMap.range (F : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) =
      (G r).map (d1b_euclid V).toLinearMap) :
    d1b_proj (G r) = F.comp (PeriodDomainGeometryGeo_leftInv F) ∧
    IsUnit (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G r))) ∧
    (PeriodDomainGeometryGeo_obl Q G r).comp F = F ∧
    d1b_proj (G r) * PeriodDomainGeometryGeo_obl Q G r = PeriodDomainGeometryGeo_obl Q G r ∧
    ∀ v, PeriodDomainGeometryGeo_obl Q G r v = 0 ↔
      v ∈ ((G (n - r + 1)).map (sigmaQ V)).map (d1b_euclid V).toLinearMap := by
  have hG' := PeriodDomainGeometryGeo_mem_compactDual hG
  have hproj : d1b_proj (G r) = F.comp (PeriodDomainGeometryGeo_leftInv F) := by
    have h := PeriodDomainGeometryGeo_starProjection_range_frame hF
    unfold d1b_proj
    simp only [← hrange]
    exact h
  have hc : IsCompl (G r) (((Q.baseChange ℂ).orthogonal (G r)).map (sigmaQ V)) := by
    rw [PeriodDomainGeometryGeo_orth_eq hG' r]; exact hG.1.hodge.isCompl r
  have hu := (PeriodDomainGeometryGeo_isCompl_iff_hodgeOp Q (G r)
    (PeriodDomainGeometryGeo_dim_orth hG' r)).mp hc
  have hobl : PeriodDomainGeometryGeo_obl Q G r =
      PeriodDomainGeometryGeo_theta V ((G r).projection _ hc) := by
    rw [PeriodDomainGeometryGeo_obl, PeriodDomainGeometryGeo_theta_hodgeProjection]
  refine ⟨hproj, hu, ?_, ?_, fun v ↦ ?_⟩
  · ext1 c
    have hFc : F c ∈ (G r).map (d1b_euclid V).toLinearMap := hrange ▸ LinearMap.mem_range_self _ c
    obtain ⟨x, hx, hxc⟩ := hFc
    rw [ContinuousLinearMap.comp_apply, hobl, ← hxc, PeriodDomainGeometryGeo_theta_apply]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [Submodule.projection_apply_of_mem_left _ hx]
  · ext1 v
    rw [ContinuousLinearMap.mul_apply, d1b_proj, Submodule.starProjection_eq_self_iff, hobl,
      PeriodDomainGeometryGeo_theta_apply]
    exact ⟨_, Submodule.projection_apply_mem _ _, rfl⟩
  · rw [hobl, PeriodDomainGeometryGeo_theta_apply, map_eq_zero_iff _ (d1b_euclid V).injective,
      Submodule.projection_apply_eq_zero_iff, PeriodDomainGeometryGeo_orth_eq hG' r]
    constructor
    · intro h; exact ⟨_, h, by simp⟩
    · rintro ⟨y, hy, hyv⟩
      rw [← hyv]; simpa using hy

/-- An operator fixing `U` and killing `K` is the projection onto `U` along `K`. -/
theorem PeriodDomainGeometryGeo_theta_projection_of {U K : Submodule ℂ (ℂ ⊗[ℚ] V)}
    (h : IsCompl U K) {T : EV →L[ℂ] EV}
    (hU : ∀ x ∈ U, T (d1b_euclid V x) = d1b_euclid V x)
    (hK : ∀ x ∈ K, T (d1b_euclid V x) = 0) :
    PeriodDomainGeometryGeo_theta V (U.projection K h) = T := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [PeriodDomainGeometryGeo_theta_apply]
  set w := (d1b_euclid V).symm v
  have ha : U.projection K h w ∈ U := Submodule.projection_apply_mem _ _
  have hb : w - U.projection K h w ∈ K := by
    have := Submodule.projection_apply_mem h.symm w
    rwa [Submodule.projection_eq_self_sub_projection] at this
  have hv : v = d1b_euclid V (U.projection K h w) + d1b_euclid V (w - U.projection K h w) := by
    rw [← map_add, add_sub_cancel, LinearEquiv.apply_symm_apply]
  conv_rhs => rw [hv]
  rw [map_add, hU _ ha, hK _ hb, add_zero]

end Frames

section Tangent

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

/-- The operator `Σ_k (1 - π) F' L π (π_r - π_{r+1})` computing the tangent vector from frames.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1 (the differential of the period map). -/
def PeriodDomainGeometryGeo_tangentOp (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V) (a : ℤ)
    (L : ℕ) (m : ℤ → ℕ) (Fz F' : (r : ℤ) → EuclideanSpace ℂ (Fin (m r)) →L[ℂ] EV) :
    EV →L[ℂ] EV :=
  ∑ k ∈ Finset.range L, ((1 - PeriodDomainGeometryGeo_obl Q G (a + k)).comp ((F' (a + k)).comp
    ((PeriodDomainGeometryGeo_leftInv (Fz (a + k))).comp (PeriodDomainGeometryGeo_obl Q G (a + k))))) *
      (PeriodDomainGeometryGeo_obl Q G (a + k) - PeriodDomainGeometryGeo_obl Q G (a + k + 1))

example (G : d1b_Flag V) (m : ℤ → ℕ) (F : (r : ℤ) → EuclideanSpace ℂ (Fin (m r)) →L[ℂ] EV) :
    EV →L[ℂ] EV := PeriodDomainGeometryGeo_tangentOp Q G 0 0 m F F

/-- The projection `π_r` of a point of `D` fixes the step and kills the conjugate step. -/
theorem PeriodDomainGeometryGeo_obl_facts {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (r : ℤ) :
    (∀ x ∈ G r, PeriodDomainGeometryGeo_obl Q G r (d1b_euclid V x) = d1b_euclid V x) ∧
    ∀ x ∈ (G (n - r + 1)).map (sigmaQ V),
      PeriodDomainGeometryGeo_obl Q G r (d1b_euclid V x) = 0 := by
  have hG' := PeriodDomainGeometryGeo_mem_compactDual hG
  have hc : IsCompl (G r) (((Q.baseChange ℂ).orthogonal (G r)).map (sigmaQ V)) := by
    rw [PeriodDomainGeometryGeo_orth_eq hG' r]; exact hG.1.hodge.isCompl r
  have hobl : PeriodDomainGeometryGeo_obl Q G r =
      PeriodDomainGeometryGeo_theta V ((G r).projection _ hc) := by
    rw [PeriodDomainGeometryGeo_obl, PeriodDomainGeometryGeo_theta_hodgeProjection]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hobl, PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply,
      Submodule.projection_apply_of_mem_left _ hx]
  · rw [hobl, PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply,
      Submodule.projection_apply_of_mem_right, map_zero]
    rwa [PeriodDomainGeometryGeo_orth_eq hG' r]

/-- **The tangent vector through frames.** -/
theorem PeriodDomainGeometryGeo_tangent_eq (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) {a : ℤ} {L : ℕ}
    (ha : Φ z a = ⊤) (hcL : Φ z (a + L) = ⊥) (m : ℤ → ℕ)
    (F : (r : ℤ) → ℂ → EuclideanSpace ℂ (Fin (m r)) →L[ℂ] EV) (W : ℤ → Set ℂ)
    (hW : ∀ k ∈ Finset.range L, IsOpen (W (a + k)))
    (hzW : ∀ k ∈ Finset.range L, z ∈ W (a + k))
    (hFd : ∀ k ∈ Finset.range L, DifferentiableAt ℂ (F (a + k)) z)
    (hFinj : ∀ k ∈ Finset.range L, ∀ w ∈ W (a + k), Function.Injective (F (a + k) w))
    (hFrange : ∀ k ∈ Finset.range L, ∀ w ∈ W (a + k),
      LinearMap.range (F (a + k) w : EuclideanSpace ℂ (Fin (m (a + k))) →ₗ[ℂ] EV) =
        (Φ w (a + k)).map (d1b_euclid V).toLinearMap) :
    d1b_tangent Q Φ z = (PeriodDomainGeometryGeo_theta V).symm
      (PeriodDomainGeometryGeo_tangentOp Q (Φ z) a L m (fun r ↦ F r z) (fun r ↦ deriv (F r) z)) := by
  have hc := PeriodDomainGeometryGeo_continuousOn_of_holomorphic Φ hΦ
  have hDc : ∀ w ∈ U, Φ w ∈ d1b_CompactDual n Q f := fun w hw ↦
    PeriodDomainGeometryGeo_mem_compactDual (hD w hw)
  set G := Φ z
  have hG := hD z hz
  have hG' := hDc z hz
  obtain ⟨hC, ho⟩ := PeriodDomainGeometryGeo_conj_mem hG
  set C := d1b_conj G
  set N := {w | w ∈ U ∧ d1b_IsOpposite n (Φ w) C}
  have hN : IsOpen N := PeriodDomainGeometryGeo_isOpen_opp_preimage Φ hU hc hDc hG' C
  have hzN : z ∈ N := ⟨hz, ho⟩
  set π : ℤ → EV →L[ℂ] EV := fun r ↦ PeriodDomainGeometryGeo_obl Q G r
  -- the projections at the centre
  have hπproj : ∀ r, PeriodDomainGeometryGeo_theta V ((G r).projection (C (n - r + 1)) (ho r)) =
      π r := fun r ↦ PeriodDomainGeometryGeo_theta_projection_of (ho r)
    (PeriodDomainGeometryGeo_obl_facts hG r).1 (PeriodDomainGeometryGeo_obl_facts hG r).2
  have hfacts : ∀ k ∈ Finset.range L, _ := fun k hk ↦
    PeriodDomainGeometryGeo_step_facts hG (a + k) (hFinj k hk z (hzW k hk)) (hFrange k hk z (hzW k hk))
  set Λ : (r : ℤ) → EV →L[ℂ] EuclideanSpace ℂ (Fin (m r)) := fun r ↦
    (PeriodDomainGeometryGeo_leftInv (F r z)).comp (π r)
  have hπF : ∀ k ∈ Finset.range L, (π (a + k)).comp (F (a + k) z) = F (a + k) z :=
    fun k hk ↦ (hfacts k hk).2.2.1
  have hΛF : ∀ k ∈ Finset.range L, (Λ (a + k)).comp (F (a + k) z) = 1 := by
    intro k hk
    show ((PeriodDomainGeometryGeo_leftInv (F (a + k) z)).comp (π (a + k))).comp (F (a + k) z) = 1
    rw [ContinuousLinearMap.comp_assoc, hπF k hk]
    exact PeriodDomainGeometryGeo_leftInv_comp (hFinj k hk z (hzW k hk))
  have hFΛ : ∀ k ∈ Finset.range L, (F (a + k) z).comp (Λ (a + k)) = π (a + k) := by
    intro k hk
    simp only [Λ, ← ContinuousLinearMap.comp_assoc, ← (hfacts k hk).1]
    exact (hfacts k hk).2.2.2.1
  have hker : ∀ k ∈ Finset.range L, LinearMap.ker ((Λ (a + k) :
      EV →L[ℂ] EuclideanSpace ℂ (Fin (m (a + k)))) : EV →ₗ[ℂ] EuclideanSpace ℂ (Fin (m (a + k)))) =
        (C (n - (a + k) + 1)).map (d1b_euclid V).toLinearMap := by
    intro k hk
    ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have h4 := (hfacts k hk).2.2.2.2 v
    constructor
    · intro h
      have : π (a + k) v = 0 := by
        have := congrArg (F (a + k) z) h
        rw [map_zero] at this
        rw [← hFΛ k hk]
        exact this
      exact h4.mp this
    · intro h
      show PeriodDomainGeometryGeo_leftInv (F (a + k) z) (π (a + k) v) = 0
      rw [h4.mpr h, map_zero]
  -- the frame projections near the centre
  set E : ℤ → ℂ → EV →L[ℂ] EV := fun r w ↦
    (F r w).comp ((Ring.inverse ((Λ r).comp (F r w))).comp (Λ r))
  have hunit : ∀ k ∈ Finset.range L, ∀ᶠ w in 𝓝 z, IsUnit ((Λ (a + k)).comp (F (a + k) w)) := by
    intro k hk
    have hcont : ContinuousAt (fun w ↦ (Λ (a + k)).comp (F (a + k) w)) z :=
      ((ContinuousLinearMap.compL ℂ _ _ _ (Λ (a + k))).continuous.continuousAt).comp
        (hFd k hk).continuousAt
    exact hcont.eventually_mem (PeriodDomainGeometryGeo_isOpen_isUnit.mem_nhds
      (by rw [hΛF k hk]; exact isUnit_one))
  have hEproj : ∀ k ∈ Finset.range L, ∀ᶠ w in 𝓝 z,
      ∀ h : IsCompl (Φ w (a + k)) (C (n - (a + k) + 1)),
        PeriodDomainGeometryGeo_theta V ((Φ w (a + k)).projection (C (n - (a + k) + 1)) h) =
          E (a + k) w := by
    intro k hk
    filter_upwards [(hW k hk).mem_nhds (hzW k hk), hunit k hk] with w hw hu h
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [PeriodDomainGeometryGeo_theta_projection_apply,
      PeriodDomainGeometryGeo_projection_eq_frame _ (F (a + k) w) (Λ (a + k))
        (hFrange k hk w hw) (hker k hk) hu]
    rfl
  -- the cell map near the centre
  set A : ℂ → EV →L[ℂ] EV := fun w ↦ ∑ k ∈ Finset.range L,
    E (a + k) w * (π (a + k) - π (a + k + 1))
  have hpiece : ∀ r, PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho r) =
      π r - π (r + 1) := by
    intro r
    rw [PeriodDomainGeometryGeo_piece, map_sub, PeriodDomainGeometryGeo_oppProj,
      PeriodDomainGeometryGeo_oppProj, hπproj, hπproj]
  have hΘcell : ∀ᶠ w in 𝓝 z, ∀ hw : d1b_IsOpposite n (Φ w) C,
      PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_cellMap ho hw a L) = A w := by
    filter_upwards [(Filter.eventually_all_finset (Finset.range L)).mpr hEproj] with w hwE hw
    rw [PeriodDomainGeometryGeo_theta_cellMap]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hpiece, PeriodDomainGeometryGeo_oppProj, hwE k hk]
  -- the value at the centre
  have hA1 : A z = 1 := by
    obtain ⟨-, hexp, -, -⟩ := PeriodDomainGeometryGeo_cellMap_spec hC hG' ho hG' ho ha hcL
    have hc0 := PeriodDomainGeometryGeo_chart_center hC hG' ho ha hcL
    have hlog : e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho ho a L) = 0 := by
      have := congrArg (fun Y : d1b_nilCoord Q C ↦ (d1b_endCoord V).symm (Y : MatV)) hc0
      simpa [PeriodDomainGeometryGeo_chart] using this
    rw [hlog, PeriodDomainGeometryGeo_expNil_zero] at hexp
    have := hΘcell.self_of_nhds ho
    rw [← hexp, map_one] at this
    exact this.symm
  -- the derivative
  have hE' : ∀ k ∈ Finset.range L, HasDerivAt (E (a + k))
      ((1 - π (a + k)).comp ((deriv (F (a + k)) z).comp (Λ (a + k)))) z := by
    intro k hk
    have := PeriodDomainGeometryGeo_hasDerivAt_frameProj (hFd k hk).hasDerivAt (Λ (a + k)) (hΛF k hk)
    rwa [hFΛ k hk] at this
  have hA' : HasDerivAt A (PeriodDomainGeometryGeo_tangentOp Q G a L m (fun r ↦ F r z)
      (fun r ↦ deriv (F r) z)) z := by
    unfold PeriodDomainGeometryGeo_tangentOp
    exact HasDerivAt.fun_sum fun k hk ↦ (hE' k hk).mul_const _
  have hlogd := PeriodDomainGeometryGeo_hasDerivAt_logPoly hA' hA1
  set Ψ : (EV →L[ℂ] EV) →L[ℂ] MatV := LinearMap.toContinuousLinearMap
    ((d1b_endCoord V).toLinearMap ∘ₗ (PeriodDomainGeometryGeo_theta V).symm.toLinearMap)
  have hMd := Ψ.hasFDerivAt.comp_hasDerivAt z hlogd
  -- the chart coordinates near the centre
  have heq : (fun w ↦ ((d1b_chartInv Q G C (Φ w) : d1b_nilCoord Q C) : MatV)) =ᶠ[𝓝 z]
      (Ψ ∘ fun w ↦ PeriodDomainGeometryGeo_logPoly (A w)) := by
    filter_upwards [hN.mem_nhds hzN, hΘcell] with w hw hwc
    have hS : Φ w ∈ PeriodDomainGeometryGeo_oppSet n Q f C := ⟨hDc w hw.1, hw.2⟩
    have h2 := PeriodDomainGeometryGeo_chartInv_eq hC hG' ho ha hcL ⟨Φ w, hS⟩
    rw [show d1b_chartInv Q G C (Φ w) = _ from h2]
    show d1b_endCoord V (e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho hw.2 a L)) = _
    simp only [Function.comp_apply, Ψ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply]
    congr 1
    show e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho hw.2 a L) =
      (PeriodDomainGeometryGeo_theta V).symm (PeriodDomainGeometryGeo_logPoly (A w))
    rw [AlgEquiv.eq_symm_apply, PeriodDomainGeometryGeo_theta_logUnipotent, hwc hw.2]
    rfl
  show (d1b_endCoord V).symm (deriv (fun w ↦ ((d1b_chartInv Q G C (Φ w) :
    d1b_nilCoord Q C) : MatV)) z) = _
  rw [heq.deriv_eq, hMd.deriv]
  simp [Ψ]

end Tangent

end HodgeLean.Foundations.Program
