module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryDefs

@[expose] public section

/-!
# Topology of the compact dual

Two subspaces `U`, `K` of a finite-dimensional inner product space are complements exactly when
`(1 - P_K) P_U + P_K (1 - P_U)` is invertible; invertibility is open, so being opposite to a
fixed flag is an open condition on the compact dual.
-/

noncomputable section

open Module Set Topology
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

section Euclid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The operator `(1 - P_K) P + P_K (1 - P)` attached to an endomorphism `P` and a subspace `K`.
Source: Kato, *Perturbation Theory for Linear Operators*, §I.4.6 (pairs of projections). -/
def PeriodDomainGeometryGeo_complOp (K : Submodule ℂ E) (P : E →L[ℂ] E) : E →L[ℂ] E :=
  (1 - K.starProjection) ∘L P + K.starProjection ∘L (1 - P)

example (K : Submodule ℂ E) (P : E →L[ℂ] E) : E →L[ℂ] E := PeriodDomainGeometryGeo_complOp K P

theorem PeriodDomainGeometryGeo_continuous_complOp (K : Submodule ℂ E) :
    Continuous (PeriodDomainGeometryGeo_complOp K) := by
  unfold PeriodDomainGeometryGeo_complOp
  fun_prop

theorem PeriodDomainGeometryGeo_isCompl_iff_isUnit (U K : Submodule ℂ E) :
    IsCompl U K ↔ IsUnit (PeriodDomainGeometryGeo_complOp K U.starProjection) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (PeriodDomainGeometryGeo_complOp K U.starProjection) ↔
      Function.Bijective (PeriodDomainGeometryGeo_complOp K U.starProjection) := by
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    exact LinearMap.injective_iff_surjective
      (f := (PeriodDomainGeometryGeo_complOp K U.starProjection : E →ₗ[ℂ] E)) |>.mp h
  rw [← hinj]
  have happly : ∀ x, PeriodDomainGeometryGeo_complOp K U.starProjection x =
      (U.starProjection x - K.starProjection (U.starProjection x)) +
        K.starProjection (x - U.starProjection x) := by
    intro x
    simp [PeriodDomainGeometryGeo_complOp]
  constructor
  · intro hc
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [happly] at hx
    set a := U.starProjection x - K.starProjection (U.starProjection x)
    set b := K.starProjection (x - U.starProjection x)
    have ha : a ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
    have hb : b ∈ K := K.starProjection_apply_mem _
    have hab : a = -b := eq_neg_of_add_eq_zero_left hx
    have ha0 : a = 0 := by
      have : a ∈ K ⊓ Kᗮ := ⟨hab ▸ K.neg_mem hb, ha⟩
      rwa [K.inf_orthogonal_eq_bot, Submodule.mem_bot] at this
    have hb0 : b = 0 := by rw [ha0] at hab; exact (neg_eq_zero.mp hab.symm)
    have hPK : U.starProjection x ∈ K := by
      rw [← Submodule.starProjection_eq_self_iff]
      exact (sub_eq_zero.mp ha0).symm
    have hP0 : U.starProjection x = 0 := by
      have : U.starProjection x ∈ U ⊓ K := ⟨U.starProjection_apply_mem x, hPK⟩
      rwa [hc.inf_eq_bot, Submodule.mem_bot] at this
    have hxK : x ∈ Kᗮ := by
      have := (Submodule.starProjection_apply_eq_zero_iff (K := K)).mp hb0
      rwa [hP0, sub_zero] at this
    have hxU : x ∈ Uᗮ := (Submodule.starProjection_apply_eq_zero_iff (K := U)).mp hP0
    have : x ∈ (U ⊔ K)ᗮ := by
      rw [← Submodule.inf_orthogonal]; exact ⟨hxU, hxK⟩
    rwa [hc.sup_eq_top, Submodule.top_orthogonal_eq_bot] at this
  · intro hi
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxU hxK
      apply hi
      rw [happly, map_zero, (Submodule.starProjection_eq_self_iff).mpr hxU,
        (Submodule.starProjection_eq_self_iff).mpr hxK]
      simp
    · rw [codisjoint_iff, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
      intro x hx
      rw [← Submodule.inf_orthogonal] at hx
      have h1 : U.starProjection x = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff (K := U)).mpr hx.1
      have h2 : K.starProjection x = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff (K := K)).mpr hx.2
      rw [Submodule.mem_bot]
      apply hi
      rw [happly, map_zero, h1, map_zero, sub_zero, sub_zero, h2, add_zero]

/-- Being a complement of a fixed subspace is an open condition on orthogonal projections. -/
theorem PeriodDomainGeometryGeo_isOpen_isCompl (K : Submodule ℂ E) :
    IsOpen {P : E →L[ℂ] E | IsUnit (PeriodDomainGeometryGeo_complOp K P)} :=
  Units.isOpen.preimage (PeriodDomainGeometryGeo_continuous_complOp K)

end Euclid

section Flag

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

theorem PeriodDomainGeometryGeo_isCompl_iff_proj (U W : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    IsCompl U W ↔
      IsUnit (PeriodDomainGeometryGeo_complOp (W.map (d1b_euclid V).toLinearMap) (d1b_proj U)) := by
  rw [d1b_proj, ← PeriodDomainGeometryGeo_isCompl_iff_isUnit]
  constructor
  · exact fun h ↦ Submodule.isCompl_map (d1b_euclid V) h
  · intro h
    have := Submodule.isCompl_map (d1b_euclid V).symm h
    rwa [← Submodule.map_comp, ← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id,
      Submodule.map_id] at this

theorem PeriodDomainGeometryGeo_continuous_proj (p : ℤ) :
    Continuous (fun G : d1b_Flag V ↦ d1b_proj (G p)) :=
  (continuous_apply p).comp (continuous_induced_dom (f := d1b_flagEmbedding V))

theorem PeriodDomainGeometryGeo_isOpen_isCompl_step (p : ℤ) (W : Submodule ℂ (ℂ ⊗[ℚ] V))
    (S : Set (d1b_Flag V)) :
    IsOpen {G : S | IsCompl ((G : d1b_Flag V) p) W} := by
  have h := (PeriodDomainGeometryGeo_isOpen_isCompl (W.map (d1b_euclid V).toLinearMap)).preimage
    ((PeriodDomainGeometryGeo_continuous_proj (V := V) p).comp
      (continuous_subtype_val (p := (· ∈ S))))
  convert h using 1
  ext G
  exact PeriodDomainGeometryGeo_isCompl_iff_proj _ _

/-- On the compact dual, steps below a step equal to `⊤` in one flag are `⊤` in every flag. -/
theorem PeriodDomainGeometryGeo_eq_top_of_le {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G₀ G : d1b_Flag V} (h₀ : G₀ ∈ d1b_CompactDual n Q f)
    (h : G ∈ d1b_CompactDual n Q f) {a p : ℤ} (ha : G₀ a = ⊤) (hp : p ≤ a) : G p = ⊤ := by
  have hGa : G a = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [h.2 a, ← h₀.2 a, ha, finrank_top]
  exact top_unique (hGa ▸ h.1.antitone hp)

theorem PeriodDomainGeometryGeo_eq_bot_of_le {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G₀ G : d1b_Flag V} (h₀ : G₀ ∈ d1b_CompactDual n Q f)
    (h : G ∈ d1b_CompactDual n Q f) {c p : ℤ} (hc : G₀ c = ⊥) (hp : c ≤ p) : G p = ⊥ := by
  have hGc : G c = ⊥ := by
    rw [← Submodule.finrank_eq_zero, h.2 c, ← h₀.2 c, hc, finrank_bot]
  exact eq_bot_iff.mpr (hGc ▸ h.1.antitone hp)

/-- A condition on the steps of flags in the compact dual which is open for each step and
automatic away from the finite window `[a, c)` is open. -/
theorem PeriodDomainGeometryGeo_isOpen_forall_step {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} (P : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V) → Prop)
    (hP : ∀ p, IsOpen {G : d1b_CompactDual n Q f | P p ((G : d1b_Flag V) p)}) :
    IsOpen {G : d1b_CompactDual n Q f | ∀ p, P p ((G : d1b_Flag V) p)} := by
  by_cases hne : (d1b_CompactDual n Q f).Nonempty
  swap
  · convert isOpen_empty using 1
    apply Set.ext
    intro G
    exact (hne ⟨_, G.2⟩).elim
  obtain ⟨G₀, h₀⟩ := hne
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc⟩ := h₀.1.separated
  have hset : {G : d1b_CompactDual n Q f | ∀ p, P p ((G : d1b_Flag V) p)} =
      (⋂ p ∈ Finset.Ico a c, {G : d1b_CompactDual n Q f | P p ((G : d1b_Flag V) p)}) ∩
        {_G | ∀ p, p ∉ Finset.Ico a c → P p (G₀ p)} := by
    ext G
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    have hst : ∀ p, p ∉ Finset.Ico a c → (G : d1b_Flag V) p = G₀ p := by
      intro p hp
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hp
      rcases hp with hp | hp
      · rw [PeriodDomainGeometryGeo_eq_top_of_le h₀ G.2 ha hp.le,
          PeriodDomainGeometryGeo_eq_top_of_le h₀ h₀ ha hp.le]
      · rw [PeriodDomainGeometryGeo_eq_bot_of_le h₀ G.2 hc hp,
          PeriodDomainGeometryGeo_eq_bot_of_le h₀ h₀ hc hp]
    constructor
    · intro h
      exact ⟨fun p _ ↦ h p, fun p hp ↦ hst p hp ▸ h p⟩
    · rintro ⟨h1, h2⟩ p
      by_cases hp : p ∈ Finset.Ico a c
      · exact h1 p hp
      · exact (hst p hp).symm ▸ h2 p hp
  rw [hset]
  exact (isOpen_biInter_finset fun p _ ↦ hP p).inter isOpen_const

end Flag

section Compact

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

/-- In a nonempty compact dual every step is an orthogonal complement, so `Q_ℂ` is
nondegenerate. -/
theorem PeriodDomainGeometryGeo_nondegenerate_of_mem {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {G : d1b_Flag V} (hG : d1b_IsIsotropicFlag n Q G) : (Q.baseChange ℂ).Nondegenerate := by
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun y hy ↦ ?_
  obtain ⟨c, hc⟩ := hG.separated
  have h := hG.orthogonal (n - c + 1)
  rw [show n - (n - c + 1) + 1 = c by ring, hc] at h
  have : y ∈ (Q.baseChange ℂ).orthogonal (G (n - c + 1)) :=
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x _ ↦ hy x
  rw [← h] at this
  simpa using this

/-- The trace of an orthogonal projection is the dimension of its range. -/
theorem PeriodDomainGeometryGeo_trace_starProjection (U : Submodule ℂ EV) :
    LinearMap.trace ℂ EV (U.starProjection : EV →ₗ[ℂ] EV) = (finrank ℂ U : ℂ) := by
  have hid : IsIdempotentElem (U.starProjection : EV →ₗ[ℂ] EV) := by
    show (U.starProjection : EV →ₗ[ℂ] EV) * U.starProjection = U.starProjection
    rw [← ContinuousLinearMap.coe_mul, U.isIdempotentElem_starProjection.eq]
  rw [(LinearMap.IsIdempotentElem.isProj_range _ hid).trace]
  have h : LinearMap.range (U.starProjection : EV →ₗ[ℂ] EV) = U := Submodule.range_starProjection U
  rw [h]

theorem PeriodDomainGeometryGeo_finrank_map_euclid (W : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    finrank ℂ (W.map (d1b_euclid V).toLinearMap) = finrank ℂ W :=
  LinearEquiv.finrank_map_eq _ _

theorem PeriodDomainGeometryGeo_map_euclid_symm (U : Submodule ℂ EV) :
    (U.map (d1b_euclid V).symm.toLinearMap).map (d1b_euclid V).toLinearMap = U := by
  rw [← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id]

theorem PeriodDomainGeometryGeo_symm_proj_mem (W : Submodule ℂ (ℂ ⊗[ℚ] V)) (x : EV) :
    (d1b_euclid V).symm (d1b_proj W x) ∈ W := by
  obtain ⟨u, hu, hux⟩ := Submodule.starProjection_apply_mem
    (W.map (d1b_euclid V).toLinearMap) x
  unfold d1b_proj
  rw [← hux]
  simpa using hu

theorem PeriodDomainGeometryGeo_proj_map_symm (U : Submodule ℂ EV) :
    d1b_proj (U.map (d1b_euclid V).symm.toLinearMap) = U.starProjection := by
  simp only [d1b_proj, PeriodDomainGeometryGeo_map_euclid_symm]

theorem PeriodDomainGeometryGeo_proj_mul_of_le {U W : Submodule ℂ (ℂ ⊗[ℚ] V)} (h : U ≤ W) :
    d1b_proj W * d1b_proj U = d1b_proj U := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.mul_apply, d1b_proj, d1b_proj, Submodule.starProjection_eq_self_iff]
  exact Submodule.map_mono h (Submodule.starProjection_apply_mem _ x)

/-- The bilinear form `Q_ℂ` read in Euclidean coordinates.
Source: Bourbaki, *Algèbre*, ch. IX, §1 (bilinear forms in coordinates). -/
def PeriodDomainGeometryGeo_euclidForm (Q : LinearMap.BilinForm ℚ V) :
    LinearMap.BilinForm ℂ EV :=
  (Q.baseChange ℂ).compl₁₂ (d1b_euclid V).symm.toLinearMap (d1b_euclid V).symm.toLinearMap

example (Q : LinearMap.BilinForm ℚ V) : LinearMap.BilinForm ℂ EV := PeriodDomainGeometryGeo_euclidForm Q

/-- A bilinear form on `EV` as a continuous bilinear map.
Source: Rudin, *Functional Analysis*, Theorem 1.21 (linear maps on finite-dimensional spaces are continuous). -/
def PeriodDomainGeometryGeo_contForm (B : LinearMap.BilinForm ℂ EV) : EV →L[ℂ] EV →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (EV →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₗ B)

example (B : LinearMap.BilinForm ℂ EV) : EV →L[ℂ] EV →L[ℂ] ℂ := PeriodDomainGeometryGeo_contForm B

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryGeo_contForm_apply (B : LinearMap.BilinForm ℂ EV) (x y : EV) :
    PeriodDomainGeometryGeo_contForm B x y = B x y := rfl

theorem PeriodDomainGeometryGeo_euclidForm_proj (Q : LinearMap.BilinForm ℚ V) {n : ℤ}
    {G : d1b_Flag V} (hG : d1b_IsIsotropicFlag n Q G) (p : ℤ) (x y : EV) :
    PeriodDomainGeometryGeo_euclidForm Q (d1b_proj (G p) x) (d1b_proj (G (n - p + 1)) y) = 0 := by
  have hx := PeriodDomainGeometryGeo_symm_proj_mem (G p) x
  have hy := PeriodDomainGeometryGeo_symm_proj_mem (G (n - p + 1)) y
  have hy' := LinearMap.BilinForm.mem_orthogonal_iff.mp ((hG.orthogonal p).le hy)
  rw [PeriodDomainGeometryGeo_euclidForm, LinearMap.compl₁₂_apply]
  exact hy' _ hx

/-- The closed conditions cutting out the image of the compact dual among families of
operators.
Source: Griffiths, Amer. J. Math. 90 (1968), §3 (the compact dual as a closed subvariety of a flag variety). -/
def PeriodDomainGeometryGeo_dualConds (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ) :
    Set (ℤ → (EV →L[ℂ] EV)) :=
  {P | (∀ p, P p * P p = P p) ∧ (∀ p, star (P p) = P p) ∧
    (∀ p, LinearMap.trace ℂ EV (P p : EV →ₗ[ℂ] EV) = (f p : ℂ)) ∧
    (∀ p q, p ≤ q → P p * P q = P q) ∧
    (∀ p x y, PeriodDomainGeometryGeo_euclidForm Q (P p x) (P (n - p + 1) y) = 0) ∧
    (∀ p, P p ∈ Metric.closedBall (0 : EV →L[ℂ] EV) 1)}

example (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ) : Set (ℤ → (EV →L[ℂ] EV)) :=
  PeriodDomainGeometryGeo_dualConds n Q f

theorem PeriodDomainGeometryGeo_isClosed_dualConds (n : ℤ) (Q : LinearMap.BilinForm ℚ V)
    (f : ℤ → ℕ) : IsClosed (PeriodDomainGeometryGeo_dualConds n Q f) := by
  have htr : Continuous fun T : EV →L[ℂ] EV ↦ LinearMap.trace ℂ EV (T : EV →ₗ[ℂ] EV) :=
    LinearMap.continuous_of_finiteDimensional
      (LinearMap.trace ℂ EV ∘ₗ ContinuousLinearMap.coeLM ℂ)
  simp only [PeriodDomainGeometryGeo_dualConds, setOf_and, setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun p ↦ isClosed_eq ?_ ?_) <|
    IsClosed.inter (isClosed_iInter fun p ↦ isClosed_eq ?_ ?_) <|
    IsClosed.inter (isClosed_iInter fun p ↦ isClosed_eq ?_ ?_) <|
    IsClosed.inter (isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
      isClosed_eq ?_ ?_) <|
    IsClosed.inter (isClosed_iInter fun p ↦ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq ?_ ?_) <|
    isClosed_iInter fun p ↦ Metric.isClosed_closedBall.preimage (continuous_apply p)
  · exact (continuous_apply p).mul (continuous_apply p)
  · exact continuous_apply p
  · exact (continuous_apply p).star
  · exact continuous_apply p
  · exact htr.comp (continuous_apply p)
  · exact continuous_const
  · exact (continuous_apply p).mul (continuous_apply q)
  · exact continuous_apply q
  · exact ((PeriodDomainGeometryGeo_contForm (PeriodDomainGeometryGeo_euclidForm Q)).continuous.comp
      ((continuous_apply p).clm_apply continuous_const)).clm_apply
      ((continuous_apply (n - p + 1)).clm_apply continuous_const)
  · exact continuous_const

theorem PeriodDomainGeometryGeo_image_subset_dualConds (n : ℤ) (Q : LinearMap.BilinForm ℚ V)
    (f : ℤ → ℕ) {G : d1b_Flag V} (hG : G ∈ d1b_CompactDual n Q f) :
    d1b_flagEmbedding V G ∈ PeriodDomainGeometryGeo_dualConds n Q f := by
  have hP : ∀ p, d1b_flagEmbedding V G p = d1b_proj (G p) := fun _ ↦ rfl
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p q hpq ↦ ?_, fun p x y ↦ ?_, fun p ↦ ?_⟩
  · rw [hP]; exact (Submodule.isIdempotentElem_starProjection _).eq
  · rw [hP]; exact isSelfAdjoint_starProjection _
  · rw [hP, d1b_proj, PeriodDomainGeometryGeo_trace_starProjection,
      PeriodDomainGeometryGeo_finrank_map_euclid, hG.2 p]
  · rw [hP, hP]; exact PeriodDomainGeometryGeo_proj_mul_of_le (hG.1.antitone hpq)
  · exact PeriodDomainGeometryGeo_euclidForm_proj Q hG.1 p x y
  · rw [hP, Metric.mem_closedBall, dist_zero_right]
    exact Submodule.starProjection_norm_le _

theorem PeriodDomainGeometryGeo_dualConds_subset_image (n : ℤ) (Q : LinearMap.BilinForm ℚ V)
    (f : ℤ → ℕ) {G₀ : d1b_Flag V} (h₀ : G₀ ∈ d1b_CompactDual n Q f)
    {P : ℤ → (EV →L[ℂ] EV)} (hPc : P ∈ PeriodDomainGeometryGeo_dualConds n Q f) :
    P ∈ d1b_flagEmbedding V '' d1b_CompactDual n Q f := by
  obtain ⟨hidem, hsa, htr, hanti, hiso, -⟩ := hPc
  have hnd := PeriodDomainGeometryGeo_nondegenerate_of_mem h₀.1
  have hdim : ∀ p, f (n - p + 1) + f p = finrank ℂ (ℂ ⊗[ℚ] V) := by
    intro p
    rw [← h₀.2, ← h₀.2, h₀.1.orthogonal p, LinearMap.BilinForm.finrank_orthogonal hnd]
    have := Submodule.finrank_le (G₀ p)
    omega
  have hsp : ∀ p, IsStarProjection (P p) := fun p ↦ ⟨hidem p, hsa p⟩
  let G : d1b_Flag V := fun p ↦ (LinearMap.range (P p : EV →ₗ[ℂ] EV)).map
    (d1b_euclid V).symm.toLinearMap
  have hproj : ∀ p, d1b_proj (G p) = P p := by
    intro p
    obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp
      (hsp p)
    show d1b_proj ((LinearMap.range (P p : EV →ₗ[ℂ] EV)).map
      (d1b_euclid V).symm.toLinearMap) = P p
    rw [PeriodDomainGeometryGeo_proj_map_symm]
    convert h.symm
  have hfin : ∀ p, finrank ℂ (G p) = f p := by
    intro p
    have h := htr p
    rw [← hproj p, d1b_proj, PeriodDomainGeometryGeo_trace_starProjection,
      PeriodDomainGeometryGeo_finrank_map_euclid] at h
    exact_mod_cast h
  have hmem : ∀ p x, (d1b_euclid V).symm (P p x) ∈ G p := fun p x ↦
    ⟨P p x, LinearMap.mem_range_self _ x, rfl⟩
  have hmem' : ∀ p u, u ∈ G p → ∃ x, u = (d1b_euclid V).symm (P p x) := by
    rintro p _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨G, ⟨⟨fun p q hpq ↦ ?_, ?_, ?_, fun p ↦ ?_⟩, hfin⟩, funext hproj⟩
  · intro u hu
    obtain ⟨x, rfl⟩ := hmem' q u hu
    rw [← hanti p q hpq, ContinuousLinearMap.mul_apply]
    exact hmem p _
  · obtain ⟨a, ha⟩ := h₀.1.exhaustive
    refine ⟨a, Submodule.eq_top_of_finrank_eq ?_⟩
    rw [hfin, ← h₀.2 a, ha, finrank_top]
  · obtain ⟨c, hc⟩ := h₀.1.separated
    refine ⟨c, ?_⟩
    rw [← Submodule.finrank_eq_zero, hfin, ← h₀.2 c, hc, finrank_bot]
  · apply Submodule.eq_of_le_of_finrank_le
    · intro v hv
      obtain ⟨y, rfl⟩ := hmem' _ v hv
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro u hu
      obtain ⟨x, rfl⟩ := hmem' _ u hu
      have := hiso p x y
      rw [PeriodDomainGeometryGeo_euclidForm, LinearMap.compl₁₂_apply] at this
      exact this
    · rw [LinearMap.BilinForm.finrank_orthogonal hnd, hfin, hfin]
      have := hdim p
      omega

/-- **The compact dual is compact.** -/
theorem PeriodDomainGeometryGeo_isCompact_compactDual (n : ℤ) (Q : LinearMap.BilinForm ℚ V)
    (f : ℤ → ℕ) : IsCompact (d1b_CompactDual n Q f) := by
  by_cases hne : (d1b_CompactDual n Q f).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isCompact_empty
  obtain ⟨G₀, h₀⟩ := hne
  rw [(Topology.IsInducing.induced (d1b_flagEmbedding V)).isCompact_iff]
  have himage : d1b_flagEmbedding V '' d1b_CompactDual n Q f =
      PeriodDomainGeometryGeo_dualConds n Q f := by
    ext P
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact PeriodDomainGeometryGeo_image_subset_dualConds n Q f hG
    · exact PeriodDomainGeometryGeo_dualConds_subset_image n Q f h₀
  rw [himage]
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : EV →L[ℂ] EV) 1)
    (PeriodDomainGeometryGeo_isClosed_dualConds n Q f) ?_
  intro P hP p _
  exact hP.2.2.2.2.2 p

end Compact

end HodgeLean.Foundations.Program
