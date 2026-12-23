module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoChart

@[expose] public section

/-!
# Holomorphic transition maps

Near a point of the overlap of two cells, the projections along a fixed subspace onto the moving
steps `exp(Y) G₀^r` are given by a holomorphic formula built from idempotents adapted to the base
point, so the chart transition is a composite of polynomials and inversion at units.
-/

noncomputable section

open Module Set Topology
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section ObliqueIdem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The projection along `K` from any idempotent with range `U`, where the attached operator is
invertible. -/
theorem PeriodDomainGeometryGeo_projection_eq_idem {U K : Submodule ℂ E} (h : IsCompl U K)
    {π : E →L[ℂ] E} (hrange : LinearMap.range (π : E →ₗ[ℂ] E) = U)
    (hL : IsUnit (PeriodDomainGeometryGeo_complOp K π)) (x : E) :
    U.projection K h x = π (Ring.inverse (PeriodDomainGeometryGeo_complOp K π)
      (((1 : E →L[ℂ] E) - K.starProjection) x)) := by
  obtain ⟨u, hu⟩ := hL
  set y := Ring.inverse (PeriodDomainGeometryGeo_complOp K π) (((1 : E →L[ℂ] E) - K.starProjection) x)
  have hy : PeriodDomainGeometryGeo_complOp K π y = ((1 : E →L[ℂ] E) - K.starProjection) x := by
    simp only [y, ← hu, Ring.inverse_unit]
    rw [← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply]
  set v := π y
  have hv : v ∈ U := hrange ▸ LinearMap.mem_range_self _ y
  have hKK : ∀ z, K.starProjection (K.starProjection z) = K.starProjection z := fun z ↦
    Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem z)
  have hxv : x - v ∈ K := by
    have h1 := congrArg ((1 : E →L[ℂ] E) - K.starProjection) hy
    simp only [PeriodDomainGeometryGeo_complOp, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply] at h1
    rw [← Submodule.starProjection_eq_self_iff]
    simp only [map_sub, map_add, hKK, sub_self, add_zero] at h1
    have : (x - v) - K.starProjection (x - v) = 0 := by
      rw [map_sub]
      have e1 : v - K.starProjection v = x - K.starProjection x := by
        simpa [v] using h1
      rw [sub_sub_sub_comm, e1, sub_self]
    exact (sub_eq_zero.mp this).symm
  have hdec : x = v + (x - v) := by abel
  conv_lhs => rw [hdec]
  rw [map_add, Submodule.projection_apply_of_mem_left h hv,
    Submodule.projection_apply_of_mem_right h hxv, add_zero]

theorem PeriodDomainGeometryGeo_range_conj {A B T : E →L[ℂ] E} (hBA : B * A = 1) (hAB : A * B = 1) :
    LinearMap.range ((A * T * B : E →L[ℂ] E) : E →ₗ[ℂ] E) =
      (LinearMap.range (T : E →ₗ[ℂ] E)).map (A : E →ₗ[ℂ] E) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨T (B w), ⟨B w, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨A w, ?_⟩
    change (A * T * B) (A w) = A (T w)
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply B A, hBA, ContinuousLinearMap.one_apply]

theorem PeriodDomainGeometryGeo_analyticAt_complOp (K : Submodule ℂ E) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {π : X → (E →L[ℂ] E)} {x : X}
    (hπ : AnalyticAt ℂ π x) : AnalyticAt ℂ (fun y ↦ PeriodDomainGeometryGeo_complOp K (π y)) x := by
  unfold PeriodDomainGeometryGeo_complOp
  simp only [← ContinuousLinearMap.mul_def]
  exact (analyticAt_const.mul hπ).add (analyticAt_const.mul (analyticAt_const.sub hπ))

theorem PeriodDomainGeometryGeo_analyticAt_inverse (u : (E →L[ℂ] E)ˣ) :
    AnalyticAt ℂ Ring.inverse (u : E →L[ℂ] E) :=
  analyticAt_inverse u

end ObliqueIdem

section Transition

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

theorem PeriodDomainGeometryGeo_analyticAt_theta (C : d1b_Flag V) (Y₀ : d1b_nilCoord Q C) :
    AnalyticAt ℂ (fun Y : d1b_nilCoord Q C ↦
      PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm (Y : MatV))) Y₀ := by
  have : (fun Y : d1b_nilCoord Q C ↦
      PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm (Y : MatV))) =
      ⇑(LinearMap.toContinuousLinearMap ((PeriodDomainGeometryGeo_theta V).toLinearMap ∘ₗ
        (d1b_endCoord V).symm.toLinearMap ∘ₗ (d1b_nilCoord Q C).subtype)) := rfl
  rw [this]
  exact ContinuousLinearMap.analyticAt _ _

theorem PeriodDomainGeometryGeo_analyticAt_theta_expNil {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X → Module.End ℂ (ℂ ⊗[ℚ] V)} {x : X}
    (hA : AnalyticAt ℂ (fun y ↦ PeriodDomainGeometryGeo_theta V (A y)) x) :
    AnalyticAt ℂ (fun y ↦ PeriodDomainGeometryGeo_theta V (e1_expNil (A y))) x := by
  simp only [PeriodDomainGeometryGeo_theta_expNil]
  exact Finset.analyticAt_fun_sum _ fun j _ ↦
    AnalyticAt.const_smul (c := ((j.factorial : ℂ)⁻¹)) (hA.pow j)

theorem PeriodDomainGeometryGeo_analyticAt_theta_logUnipotent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X → Module.End ℂ (ℂ ⊗[ℚ] V)} {x : X}
    (hA : AnalyticAt ℂ (fun y ↦ PeriodDomainGeometryGeo_theta V (A y)) x) :
    AnalyticAt ℂ (fun y ↦ PeriodDomainGeometryGeo_theta V (e1_logUnipotent (A y))) x := by
  simp only [PeriodDomainGeometryGeo_theta_logUnipotent]
  exact Finset.analyticAt_fun_sum _ fun j _ ↦
    AnalyticAt.const_smul (c := ((-1 : ℂ) ^ j / (j + 1)))
      ((hA.sub (analyticAt_const (v := (1 : EV →L[ℂ] EV)))).pow (j + 1))

omit [Module.Finite ℚ V] in
/-- A continuous linear projection onto a submodule of matrix space. -/
theorem PeriodDomainGeometryGeo_exists_proj (S : Submodule ℂ MatV) :
    ∃ p : MatV →L[ℂ] S, ∀ z : S, p z = z := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  exact ⟨LinearMap.toContinuousLinearMap (S.projectionOnto T hT), fun z ↦
    Submodule.projectionOnto_apply_left hT z⟩

theorem PeriodDomainGeometryGeo_theta_map (g : Module.End ℂ (ℂ ⊗[ℚ] V)) (W : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    (W.map g).map (d1b_euclid V).toLinearMap =
      (W.map (d1b_euclid V).toLinearMap).map
        ((PeriodDomainGeometryGeo_theta V g : EV →L[ℂ] EV) : EV →ₗ[ℂ] EV) := by
  ext v
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨d1b_euclid V w, ⟨w, hw, rfl⟩, by simp [PeriodDomainGeometryGeo_theta_apply]⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨g w, ⟨w, hw, rfl⟩, by simp [PeriodDomainGeometryGeo_theta_apply]⟩

/-- Projections along subspaces in Euclidean coordinates, from an adapted idempotent. -/
theorem PeriodDomainGeometryGeo_theta_projection_idem {U K : Submodule ℂ (ℂ ⊗[ℚ] V)}
    (h : IsCompl U K) {π : EV →L[ℂ] EV}
    (hrange : LinearMap.range (π : EV →ₗ[ℂ] EV) = U.map (d1b_euclid V).toLinearMap)
    (hL : IsUnit (PeriodDomainGeometryGeo_complOp (K.map (d1b_euclid V).toLinearMap) π)) :
    PeriodDomainGeometryGeo_theta V (U.projection K h) =
      π * Ring.inverse (PeriodDomainGeometryGeo_complOp (K.map (d1b_euclid V).toLinearMap) π) *
        ((1 : EV →L[ℂ] EV) - (K.map (d1b_euclid V).toLinearMap).starProjection) := by
  have h' : IsCompl (U.map (d1b_euclid V).toLinearMap) (K.map (d1b_euclid V).toLinearMap) :=
    Submodule.isCompl_map (d1b_euclid V) h
  rw [PeriodDomainGeometryGeo_theta_projection h]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have e1 := PeriodDomainGeometryGeo_projection_eq h' v
  have e2 := PeriodDomainGeometryGeo_projection_eq_idem h' hrange hL v
  simp only [ContinuousLinearMap.mul_apply]
  rw [d1b_proj, ← e1, e2]

theorem PeriodDomainGeometryGeo_isOpen_oppDomain {C C₁ G₀ : d1b_Flag V}
    (hC : C ∈ d1b_CompactDual n Q f) (h₀ : G₀ ∈ d1b_CompactDual n Q f) :
    IsOpen {Y : d1b_nilCoord Q C | d1b_IsOpposite n (d1b_cell G₀ (Y : _)) C₁} := by
  have hXmem : ∀ Y : d1b_nilCoord Q C, (d1b_endCoord V).symm (Y : MatV) ∈ d1b_nil Q C := by
    rintro ⟨_, X, hX, rfl⟩
    simpa using hX
  have hcont : Continuous fun Y : d1b_nilCoord Q C ↦
      (⟨d1b_cell G₀ (Y : _), PeriodDomainGeometryGeo_cell_mem hC h₀ (hXmem Y)⟩ :
        d1b_CompactDual n Q f) :=
    (PeriodDomainGeometryGeo_continuous_cell hC G₀).subtype_mk _
  have hopen : IsOpen {G : d1b_CompactDual n Q f | d1b_IsOpposite n (G : d1b_Flag V) C₁} :=
    PeriodDomainGeometryGeo_isOpen_forall_step (fun p U ↦ IsCompl U (C₁ (n - p + 1)))
      fun p ↦ PeriodDomainGeometryGeo_isOpen_isCompl_step p _ _
  exact hopen.preimage hcont

/-- The logarithm polynomial on operators.
Source: Bourbaki, *Groupes et algèbres de Lie*, ch. II, §6 (logarithm of a unipotent operator). -/
def PeriodDomainGeometryGeo_logPoly (T : EV →L[ℂ] EV) : EV →L[ℂ] EV :=
  ∑ j ∈ Finset.range (finrank ℂ (ℂ ⊗[ℚ] V)), ((-1 : ℂ) ^ j / (j + 1)) • (T - 1) ^ (j + 1)

example (T : EV →L[ℂ] EV) : EV →L[ℂ] EV := PeriodDomainGeometryGeo_logPoly (V := V) T

/-- **Chart transitions are holomorphic.** -/
theorem PeriodDomainGeometryGeo_analyticOnNhd_transition {G₀ C G₁ C₁ : d1b_Flag V}
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (hC : C ∈ d1b_CompactDual n Q f)
    (h₁ : G₁ ∈ d1b_CompactDual n Q f) (hC₁ : C₁ ∈ d1b_CompactDual n Q f)
    (ho₁ : d1b_IsOpposite n G₁ C₁) :
    AnalyticOnNhd ℂ (fun Y : d1b_nilCoord Q C ↦ d1b_chartInv Q G₁ C₁ (d1b_cell G₀ (Y : _)))
      {Y | d1b_IsOpposite n (d1b_cell G₀ (Y : _)) C₁} := by
  intro Y₀ hY₀
  obtain ⟨a, ha⟩ := h₁.1.exhaustive
  obtain ⟨c, hc⟩ := h₁.1.separated
  set L := (c - a).toNat
  have hcL : G₁ (a + L) = ⊥ := eq_bot_iff.mpr (hc ▸ h₁.1.antitone (by omega))
  have hXmem : ∀ Y : d1b_nilCoord Q C, (d1b_endCoord V).symm (Y : MatV) ∈ d1b_nil Q C := by
    rintro ⟨_, X, hX, rfl⟩
    simpa using hX
  have hnil : ∀ Y : d1b_nilCoord Q C, IsNilpotent ((d1b_endCoord V).symm (Y : MatV)) := fun Y ↦
    PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 _ (hXmem Y).2
  set S₁ := PeriodDomainGeometryGeo_oppSet n Q f C₁
  have hcellS : ∀ Y : d1b_nilCoord Q C, d1b_IsOpposite n (d1b_cell G₀ (Y : _)) C₁ →
      d1b_cell G₀ (Y : _) ∈ S₁ := fun Y hY ↦
    ⟨PeriodDomainGeometryGeo_cell_mem hC h₀ (hXmem Y), hY⟩
  have hinj₁ := (PeriodDomainGeometryGeo_isEmbedding_cell hC₁ h₁ ho₁).injective
  set χ := PeriodDomainGeometryGeo_chart hC₁ h₁ ho₁ ha hcL
  have hchartInv : ∀ G : S₁, d1b_chartInv Q G₁ C₁ G = χ G := by
    intro G
    have hcell : d1b_cell G₁ ((χ G : d1b_nilCoord Q C₁) : MatV) = G := by
      obtain ⟨-, hexp, -, hmap⟩ :=
        PeriodDomainGeometryGeo_cellMap_spec hC₁ h₁ ho₁ G.2.1 G.2.2 ha hcL
      funext p
      show (G₁ p).map (e1_expNil ((d1b_endCoord V).symm (d1b_endCoord V
        (e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho₁ G.2.2 a L))))) = (G : d1b_Flag V) p
      rw [LinearEquiv.symm_apply_apply, hexp, hmap]
    unfold d1b_chartInv
    conv_lhs => rw [← hcell]
    exact Function.leftInverse_invFun hinj₁ _
  -- the adapted idempotents
  set A : d1b_nilCoord Q C → (EV →L[ℂ] EV) := fun Y ↦
    PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (Y : MatV)))
  set B : d1b_nilCoord Q C → (EV →L[ℂ] EV) := fun Y ↦
    PeriodDomainGeometryGeo_theta V (e1_expNil (-(d1b_endCoord V).symm (Y : MatV)))
  have hBA : ∀ Y, B Y * A Y = 1 := fun Y ↦ by
    simp only [A, B]; rw [← map_mul, PeriodDomainGeometryGeo_expNil_neg_mul (hnil Y), map_one]
  have hAB : ∀ Y, A Y * B Y = 1 := fun Y ↦ by
    simp only [A, B]; rw [← map_mul, PeriodDomainGeometryGeo_expNil_mul_neg (hnil Y), map_one]
  set K : ℤ → Submodule ℂ EV := fun r ↦ (C₁ (n - r + 1)).map (d1b_euclid V).toLinearMap
  set π₀ : ℤ → (EV →L[ℂ] EV) := fun r ↦ B Y₀ * d1b_proj (d1b_cell G₀ (Y₀ : _) r) * A Y₀
  set π : ℤ → d1b_nilCoord Q C → (EV →L[ℂ] EV) := fun r Y ↦ A Y * π₀ r * B Y
  have hπ₀ : ∀ r, π r Y₀ = d1b_proj (d1b_cell G₀ (Y₀ : _) r) := fun r ↦ by
    have : π r Y₀ = A Y₀ * B Y₀ * d1b_proj (d1b_cell G₀ (Y₀ : _) r) * (A Y₀ * B Y₀) := by
      simp only [π, π₀, mul_assoc]
    rw [this, hAB, one_mul, mul_one]
  have hπrange : ∀ r Y, LinearMap.range (π r Y : EV →ₗ[ℂ] EV) =
      (d1b_cell G₀ (Y : _) r).map (d1b_euclid V).toLinearMap := by
    intro r Y
    have hP : LinearMap.range ((d1b_proj (d1b_cell G₀ (Y₀ : _) r) : EV →L[ℂ] EV) : EV →ₗ[ℂ] EV) =
        (d1b_cell G₀ (Y₀ : _) r).map (d1b_euclid V).toLinearMap :=
      Submodule.range_starProjection _
    have hc : ∀ Y : d1b_nilCoord Q C, (d1b_cell G₀ (Y : _) r).map (d1b_euclid V).toLinearMap =
        ((G₀ r).map (d1b_euclid V).toLinearMap).map (A Y : EV →ₗ[ℂ] EV) := fun Y ↦
      PeriodDomainGeometryGeo_theta_map _ _
    simp only [π, π₀]
    rw [PeriodDomainGeometryGeo_range_conj (hBA Y) (hAB Y),
      PeriodDomainGeometryGeo_range_conj (hAB Y₀) (hBA Y₀), hP, hc Y₀, hc Y]
    congr 1
    rw [← Submodule.map_comp]
    have h1 : ((B Y₀ : EV →L[ℂ] EV) : EV →ₗ[ℂ] EV) ∘ₗ ((A Y₀ : EV →L[ℂ] EV) : EV →ₗ[ℂ] EV) =
        LinearMap.id := by
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply]
      rw [← ContinuousLinearMap.mul_apply, hBA, ContinuousLinearMap.one_apply]
    rw [h1, Submodule.map_id]
  have hunit₀ : ∀ r, IsUnit (PeriodDomainGeometryGeo_complOp (K r) (π r Y₀)) := fun r ↦ by
    rw [hπ₀]; exact (PeriodDomainGeometryGeo_isCompl_iff_proj _ _).mp (hY₀ r)
  have hAc : Continuous A := PeriodDomainGeometryGeo_continuous_theta_expNil
    (PeriodDomainGeometryGeo_continuous_theta_endCoord.comp continuous_subtype_val)
  have hBc : Continuous B := PeriodDomainGeometryGeo_continuous_theta_expNil (by
    simp only [map_neg]
    exact (PeriodDomainGeometryGeo_continuous_theta_endCoord.comp continuous_subtype_val).neg)
  have hπc : ∀ r, Continuous (π r) := fun r ↦ (hAc.mul continuous_const).mul hBc
  set N : Set (d1b_nilCoord Q C) := {Y | d1b_IsOpposite n (d1b_cell G₀ (Y : _)) C₁} ∩
    ⋂ k ∈ Finset.range L, {Y | IsUnit (PeriodDomainGeometryGeo_complOp (K (a + k)) (π (a + k) Y))}
  have hNopen : IsOpen N :=
    (PeriodDomainGeometryGeo_isOpen_oppDomain hC h₀).inter (isOpen_biInter_finset fun k _ ↦
      (PeriodDomainGeometryGeo_isOpen_isCompl (K (a + k))).preimage (hπc _))
  have hY₀N : Y₀ ∈ N := ⟨hY₀, mem_iInter₂.mpr fun k _ ↦ hunit₀ _⟩
  set E : ℤ → d1b_nilCoord Q C → (EV →L[ℂ] EV) := fun r Y ↦
    π r Y * Ring.inverse (PeriodDomainGeometryGeo_complOp (K r) (π r Y)) *
      ((1 : EV →L[ℂ] EV) - (K r).starProjection)
  set Mfun : d1b_nilCoord Q C → MatV := fun Y ↦ d1b_endCoord V ((PeriodDomainGeometryGeo_theta V).symm
    (PeriodDomainGeometryGeo_logPoly (∑ k ∈ Finset.range L,
      E (a + k) Y * PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho₁ (a + k)))))
  have hMfun : ∀ Y (hY : Y ∈ N), (χ ⟨d1b_cell G₀ (Y : _), hcellS Y hY.1⟩ : MatV) = Mfun Y := by
    intro Y hY
    have hE : ∀ k ∈ Finset.range L, PeriodDomainGeometryGeo_theta V
        (PeriodDomainGeometryGeo_oppProj hY.1 (a + k)) = E (a + k) Y := fun k hk ↦
      PeriodDomainGeometryGeo_theta_projection_idem (hY.1 (a + k)) (hπrange _ Y)
        (mem_iInter₂.mp hY.2 k hk)
    have hE' : ∑ k ∈ Finset.range L, PeriodDomainGeometryGeo_theta V
        (PeriodDomainGeometryGeo_oppProj hY.1 (a + k)) *
          PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho₁ (a + k)) =
        ∑ k ∈ Finset.range L, E (a + k) Y *
          PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho₁ (a + k)) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hE k hk]
    show d1b_endCoord V (e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho₁ hY.1 a L)) = Mfun Y
    apply congrArg (d1b_endCoord V)
    apply (PeriodDomainGeometryGeo_theta V).injective
    rw [AlgEquiv.apply_symm_apply, PeriodDomainGeometryGeo_theta_logUnipotent,
      PeriodDomainGeometryGeo_theta_cellMap, hE']
    rfl
  -- analyticity
  have hA : AnalyticAt ℂ A Y₀ :=
    PeriodDomainGeometryGeo_analyticAt_theta_expNil (PeriodDomainGeometryGeo_analyticAt_theta C Y₀)
  have hB : AnalyticAt ℂ B Y₀ := PeriodDomainGeometryGeo_analyticAt_theta_expNil (by
    simp only [map_neg]
    exact (PeriodDomainGeometryGeo_analyticAt_theta C Y₀).neg)
  have hπan : ∀ r, AnalyticAt ℂ (π r) Y₀ := fun r ↦ (hA.mul analyticAt_const).mul hB
  have hEan : ∀ r, AnalyticAt ℂ (E r) Y₀ := by
    intro r
    obtain ⟨u, hu⟩ := hunit₀ r
    exact ((hπan r).mul ((PeriodDomainGeometryGeo_analyticAt_inverse u).comp_of_eq
      (PeriodDomainGeometryGeo_analyticAt_complOp (K r) (hπan r)) hu.symm)).mul analyticAt_const
  have hsum : AnalyticAt ℂ (fun Y ↦ ∑ k ∈ Finset.range L,
      E (a + k) Y * PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho₁ (a + k))) Y₀ :=
    Finset.analyticAt_fun_sum _ fun k _ ↦ (hEan _).mul analyticAt_const
  have hlog : AnalyticAt ℂ (fun Y ↦ PeriodDomainGeometryGeo_logPoly (∑ k ∈ Finset.range L,
      E (a + k) Y * PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho₁ (a + k)))) Y₀ := by
    unfold PeriodDomainGeometryGeo_logPoly
    exact Finset.analyticAt_fun_sum _ fun j _ ↦
      AnalyticAt.const_smul (c := ((-1 : ℂ) ^ j / (j + 1)))
        ((hsum.sub (analyticAt_const (v := (1 : EV →L[ℂ] EV)))).pow (j + 1))
  have hMan : AnalyticAt ℂ Mfun Y₀ :=
    (LinearMap.toContinuousLinearMap ((d1b_endCoord V).toLinearMap ∘ₗ
      (PeriodDomainGeometryGeo_theta V).symm.toLinearMap)).analyticAt _ |>.comp hlog
  obtain ⟨p, hp⟩ := PeriodDomainGeometryGeo_exists_proj (d1b_nilCoord Q C₁)
  have heq : (fun Y ↦ p (Mfun Y)) =ᶠ[𝓝 Y₀]
      (fun Y : d1b_nilCoord Q C ↦ d1b_chartInv Q G₁ C₁ (d1b_cell G₀ (Y : _))) := by
    filter_upwards [hNopen.mem_nhds hY₀N] with Y hY
    show p (Mfun Y) = d1b_chartInv Q G₁ C₁
      ((⟨d1b_cell G₀ (Y : _), hcellS Y hY.1⟩ : S₁) : d1b_Flag V)
    rw [hchartInv, ← hMfun Y hY, hp]
  exact ((p.analyticAt _).comp hMan).congr heq

end Transition

end HodgeLean.Foundations.Program
