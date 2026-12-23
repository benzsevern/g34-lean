module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoCell
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoTop

@[expose] public section

/-!
# Charts of the compact dual

* `log (exp X) = X` for nilpotent `X`.
* The orthogonal projection onto the range of an idempotent `E` is `E (E + E† - 1)⁻¹`, and the
  projection onto `U` along `K` is `P_U L⁻¹ (1 - P_K)` with `L = (1 - P_K) P_U + P_K (1 - P_U)`;
  both depend continuously on the data.
* The cell map `Y ↦ exp(Y) G₀` is a topological embedding of `𝔫_C`.
-/

noncomputable section

open Module Set Topology
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Log

variable {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- `exp Z = 1 + Z w` with `w = Σ Z^i / (i + 1)!`. -/
theorem PeriodDomainGeometryGeo_expNil_eq_one_add_mul {Z : Module.End K W} (hZ : IsNilpotent Z) :
    e1_expNil Z = 1 + Z * ∑ i ∈ Finset.range (Module.finrank K W),
      ((i + 1).factorial : K)⁻¹ • Z ^ i := by
  have hZm : Z ^ Module.finrank K W = 0 := LimitMixedHodgeTop2.nilpotent_pow_finrank_eq_zero hZ
  have h := Finset.sum_range_succ' (fun i ↦ ((i.factorial : K)⁻¹) • Z ^ i) (Module.finrank K W)
  have h2 := Finset.sum_range_succ (fun i ↦ ((i.factorial : K)⁻¹) • Z ^ i) (Module.finrank K W)
  rw [hZm, smul_zero, add_zero] at h2
  unfold e1_expNil
  rw [← h2, h]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Finset.mul_sum,
    mul_smul_comm, ← pow_succ']
  abel

/-- `exp Z = 1 + Z w` with `w` a unit commuting with `Z`. -/
theorem PeriodDomainGeometryGeo_expNil_eq_one_add {Z : Module.End K W} (hZ : IsNilpotent Z) :
    ∃ w, Commute Z w ∧ e1_expNil Z = 1 + Z * w ∧ IsUnit w := by
  set m := Module.finrank K W
  have hZm : Z ^ m = 0 := LimitMixedHodgeTop2.nilpotent_pow_finrank_eq_zero hZ
  set w : Module.End K W := ∑ i ∈ Finset.range m, ((i + 1).factorial : K)⁻¹ • Z ^ i
  have hcw : Commute Z w :=
    Commute.sum_right _ _ _ fun i _ ↦ ((Commute.refl Z).pow_right i).smul_right _
  have hexp : e1_expNil Z = 1 + Z * w := by
    have h := Finset.sum_range_succ' (fun i ↦ ((i.factorial : K)⁻¹) • Z ^ i) m
    have h2 := Finset.sum_range_succ (fun i ↦ ((i.factorial : K)⁻¹) • Z ^ i) m
    rw [hZm, smul_zero, add_zero] at h2
    unfold e1_expNil
    rw [← h2, h]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, w,
      Finset.mul_sum, mul_smul_comm, ← pow_succ']
    abel
  refine ⟨w, hcw, hexp, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have : Subsingleton (Module.End K W) := by
      have h1' : (1 : Module.End K W) = 0 := by rw [← pow_zero Z]; rwa [hm] at hZm
      exact subsingleton_of_zero_eq_one h1'.symm
    exact isUnit_of_subsingleton w
  · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hw1 : w = 1 + Z * ∑ i ∈ Finset.range m', ((i + 2).factorial : K)⁻¹ • Z ^ i := by
      simp only [w, hm', Finset.sum_range_succ', Finset.mul_sum, mul_smul_comm, ← pow_succ']
      simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul]
      rw [add_comm]
    rw [hw1]
    refine IsNilpotent.isUnit_one_add (Commute.isNilpotent_mul_right ?_ hZ)
    exact (Commute.sum_right _ _ _ fun i _ ↦ ((Commute.refl Z).pow_right i).smul_right _)

/-- A nilpotent endomorphism with exponential `1` vanishes. -/
theorem PeriodDomainGeometryGeo_eq_zero_of_expNil_eq_one {Z : Module.End K W}
    (hZ : IsNilpotent Z) (h1 : e1_expNil Z = 1) : Z = 0 := by
  obtain ⟨w, -, hexp, hw⟩ := PeriodDomainGeometryGeo_expNil_eq_one_add hZ
  rw [hexp] at h1
  have : Z * w = 0 := by
    have := congrArg (· - 1) h1
    simpa using this
  exact (hw.mul_left_eq_zero).mp this

/-- `log (exp X) = X` for nilpotent `X`. -/
theorem PeriodDomainGeometryGeo_logUnipotent_expNil {X : Module.End K W} (hX : IsNilpotent X) :
    e1_logUnipotent (e1_expNil X) = X := by
  set g := e1_expNil X
  obtain ⟨w, hcw, hexp, -⟩ := PeriodDomainGeometryGeo_expNil_eq_one_add hX
  have hg : IsNilpotent (g - 1) := by
    show IsNilpotent (e1_expNil X - 1)
    rw [hexp, add_sub_cancel_left]
    exact hcw.isNilpotent_mul_right hX
  set Y := e1_logUnipotent g
  have hY : IsNilpotent Y := e1_logUnipotent_isNilpotent hg
  have hYexp : e1_expNil Y = g := e1_expNil_logUnipotent hg
  have hgX : Commute g X := LimitMixedHodgeTop2.commute_expNil (Commute.refl X)
  have hYX : Commute Y X := by
    simp only [Y, e1_logUnipotent]
    exact Commute.sum_left _ _ _ fun j _ ↦
      ((hgX.sub_left (Commute.one_left X)).pow_left _).smul_left _
  have hZ : IsNilpotent (Y - X) := hYX.isNilpotent_sub hY hX
  have hZX : Commute (Y - X) X := hYX.sub_left (Commute.refl X)
  have hsplit := LimitMixedHodgeTop2.expNil_add_of_commute hZX hZ hX
  rw [sub_add_cancel, hYexp] at hsplit
  have hunit : IsUnit g := LimitMixedHodgeTop2.expNil_isUnit hX
  have h1 : e1_expNil (Y - X) = 1 := by
    apply hunit.mul_left_injective
    simp only
    rw [one_mul]
    exact hsplit.symm
  exact sub_eq_zero.mp (PeriodDomainGeometryGeo_eq_zero_of_expNil_eq_one hZ h1)

end Log

section Toolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

open scoped InnerProductSpace

/-- The operator `E + E† - 1` of an endomorphism.
Source: Kato, *Perturbation Theory for Linear Operators*, §I.6.8 (the orthogonal projection onto the range of an idempotent). -/
def PeriodDomainGeometryGeo_idemOp (P : E →L[ℂ] E) : E →L[ℂ] E := P + star P - 1

example (P : E →L[ℂ] E) : E →L[ℂ] E := PeriodDomainGeometryGeo_idemOp P

theorem PeriodDomainGeometryGeo_continuous_idemOp :
    Continuous (PeriodDomainGeometryGeo_idemOp (E := E)) := by
  unfold PeriodDomainGeometryGeo_idemOp
  exact (continuous_id.add continuous_star).sub continuous_const

/-- For an idempotent `P`, the operator `P + P† - 1` is invertible. -/
theorem PeriodDomainGeometryGeo_isUnit_idemOp {P : E →L[ℂ] E} (hP : P * P = P) :
    IsUnit (PeriodDomainGeometryGeo_idemOp P) := by
  set A := star P
  have hA : A * A = A := by rw [← star_mul, hP]
  set M := PeriodDomainGeometryGeo_idemOp P
  have hM2 : M * M = 1 + star (P - A) * (P - A) := by
    have hA' : star P * star P = star P := hA
    simp only [M, PeriodDomainGeometryGeo_idemOp, star_sub, star_star, A, mul_add, add_mul,
      mul_sub, sub_mul, mul_one, one_mul, hP, hA']
    abel
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h2 : (M * M) x = 0 := by rw [ContinuousLinearMap.mul_apply, hx, map_zero]
    rw [hM2] at h2
    have h3 : ⟪x, x⟫_ℂ + ⟪(P - A) x, (P - A) x⟫_ℂ = 0 := by
      have := congrArg (fun y ↦ ⟪x, y⟫_ℂ) h2
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.mul_apply, inner_add_right, inner_zero_right] at this
      rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at this
    have h4 := congrArg Complex.re h3
    rw [Complex.add_re, Complex.zero_re] at h4
    have h5 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) x
      simpa using this
    have h6 : 0 ≤ (⟪(P - A) x, (P - A) x⟫_ℂ).re := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) ((P - A) x)
      simp only [RCLike.re_to_complex] at this
      rw [this]; positivity
    rw [h5] at h4
    have : ‖x‖ ^ 2 = 0 := by linarith [sq_nonneg ‖x‖]
    simpa using this
  exact ⟨hinj, LinearMap.injective_iff_surjective (f := (M : E →ₗ[ℂ] E)) |>.mp hinj⟩

/-- **The orthogonal projection onto the range of an idempotent.** -/
theorem PeriodDomainGeometryGeo_starProjection_range {P : E →L[ℂ] E} (hP : P * P = P) :
    (LinearMap.range (P : E →ₗ[ℂ] E)).starProjection =
      P * Ring.inverse (PeriodDomainGeometryGeo_idemOp P) := by
  obtain ⟨u, hu⟩ := PeriodDomainGeometryGeo_isUnit_idemOp hP
  set A := star P
  have hA : A * A = A := by rw [← star_mul, hP]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨_, rfl⟩
  · rintro _ ⟨z, rfl⟩
    set y := Ring.inverse (PeriodDomainGeometryGeo_idemOp P) x
    have hy : PeriodDomainGeometryGeo_idemOp P y = x := by
      simp only [y, ← hu, Ring.inverse_unit]
      rw [← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply]
    change ⟪x - P y, P z⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    have : star P (x - P y) = 0 := by
      rw [← hy]
      simp only [PeriodDomainGeometryGeo_idemOp, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, map_sub, map_add]
      have h1 : star P (P y) + star P (star P y) - star P y - star P (P y) =
          (A * A) y - A y := by
        simp only [ContinuousLinearMap.mul_apply, A]; abel
      rw [h1, hA, sub_self]
    rw [this, inner_zero_left]

/-- **The projection along a subspace.** -/
theorem PeriodDomainGeometryGeo_projection_eq {U K : Submodule ℂ E} (h : IsCompl U K)
    (x : E) : U.projection K h x = U.starProjection
      (Ring.inverse (PeriodDomainGeometryGeo_complOp K U.starProjection)
        (((1 : E →L[ℂ] E) - K.starProjection) x)) := by
  have hL := (PeriodDomainGeometryGeo_isCompl_iff_isUnit U K).mp h
  obtain ⟨u, hu⟩ := hL
  set y := Ring.inverse (PeriodDomainGeometryGeo_complOp K U.starProjection)
    (((1 : E →L[ℂ] E) - K.starProjection) x)
  have hy : PeriodDomainGeometryGeo_complOp K U.starProjection y =
      ((1 : E →L[ℂ] E) - K.starProjection) x := by
    simp only [y, ← hu, Ring.inverse_unit]
    rw [← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply]
  set v := U.starProjection y
  have hv : v ∈ U := U.starProjection_apply_mem y
  have hxv : x - v ∈ K := by
    have h1 := congrArg ((1 : E →L[ℂ] E) - K.starProjection) hy
    simp only [PeriodDomainGeometryGeo_complOp, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply] at h1
    rw [← Submodule.starProjection_eq_self_iff]
    have hKK : ∀ z, K.starProjection (K.starProjection z) = K.starProjection z := fun z ↦
      Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem z)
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

/-- The orthogonal projection onto the range of a continuous family of idempotents is
continuous. -/
theorem PeriodDomainGeometryGeo_continuous_starProjection_idem {X : Type*} [TopologicalSpace X]
    {T : X → (E →L[ℂ] E)} (hT : Continuous T) (hidem : ∀ x, T x * T x = T x) :
    Continuous fun x ↦ T x * Ring.inverse (PeriodDomainGeometryGeo_idemOp (T x)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨u, hu⟩ := PeriodDomainGeometryGeo_isUnit_idemOp (hidem x)
  exact hT.continuousAt.mul ((NormedRing.inverse_continuousAt u).comp_of_eq
    ((PeriodDomainGeometryGeo_continuous_idemOp.comp hT).continuousAt) hu.symm)

/-- The projection along a fixed subspace onto a continuously varying complement is
continuous. -/
theorem PeriodDomainGeometryGeo_continuousAt_oblique {X : Type*} [TopologicalSpace X]
    {P : X → (E →L[ℂ] E)} (hP : Continuous P) (K : Submodule ℂ E) {x : X}
    (hx : IsUnit (PeriodDomainGeometryGeo_complOp K (P x))) :
    ContinuousAt (fun y ↦ P y * Ring.inverse (PeriodDomainGeometryGeo_complOp K (P y)) *
      ((1 : E →L[ℂ] E) - K.starProjection)) x := by
  obtain ⟨u, hu⟩ := hx
  refine (hP.continuousAt.mul ((NormedRing.inverse_continuousAt u).comp_of_eq
    (((PeriodDomainGeometryGeo_continuous_complOp K).comp hP).continuousAt) hu.symm)).mul
    continuousAt_const

end Toolkit

section Transport

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

variable (V) in
/-- Endomorphisms of `ℂ ⊗ V` as continuous operators on Euclidean coordinates.
Source: Bourbaki, *Algèbre*, ch. II, §10 (matrices of endomorphisms). -/
def PeriodDomainGeometryGeo_theta : Module.End ℂ (ℂ ⊗[ℚ] V) ≃ₐ[ℂ] (EV →L[ℂ] EV) :=
  ((d1b_euclid V).conjAlgEquiv ℂ).trans (Module.End.toContinuousLinearMap EV)

example : Module.End ℂ (ℂ ⊗[ℚ] V) ≃ₐ[ℂ] (EV →L[ℂ] EV) := PeriodDomainGeometryGeo_theta V

theorem PeriodDomainGeometryGeo_theta_apply (X : Module.End ℂ (ℂ ⊗[ℚ] V)) (v : EV) :
    PeriodDomainGeometryGeo_theta V X v = d1b_euclid V (X ((d1b_euclid V).symm v)) := rfl

theorem PeriodDomainGeometryGeo_continuous_theta_endCoord :
    Continuous fun Y : MatV ↦ PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm Y) :=
  LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ)
    (((PeriodDomainGeometryGeo_theta V).toLinearMap).comp (d1b_endCoord V).symm.toLinearMap)

theorem PeriodDomainGeometryGeo_continuous_endCoord_theta_symm :
    Continuous fun T : EV →L[ℂ] EV ↦ d1b_endCoord V ((PeriodDomainGeometryGeo_theta V).symm T) :=
  LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ)
    ((d1b_endCoord V).toLinearMap.comp (PeriodDomainGeometryGeo_theta V).symm.toLinearMap)

theorem PeriodDomainGeometryGeo_theta_expNil (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    PeriodDomainGeometryGeo_theta V (e1_expNil X) =
      ∑ j ∈ Finset.range (finrank ℂ (ℂ ⊗[ℚ] V)),
        ((j.factorial : ℂ)⁻¹) • (PeriodDomainGeometryGeo_theta V X) ^ j := by
  simp [e1_expNil, map_sum, map_smul, map_pow]

theorem PeriodDomainGeometryGeo_theta_logUnipotent (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    PeriodDomainGeometryGeo_theta V (e1_logUnipotent X) =
      ∑ j ∈ Finset.range (finrank ℂ (ℂ ⊗[ℚ] V)),
        ((-1 : ℂ) ^ j / (j + 1)) • (PeriodDomainGeometryGeo_theta V X - 1) ^ (j + 1) := by
  simp [e1_logUnipotent, map_sum, map_smul, map_pow, map_sub]

theorem PeriodDomainGeometryGeo_range_theta (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    LinearMap.range ((PeriodDomainGeometryGeo_theta V X : EV →L[ℂ] EV) : EV →ₗ[ℂ] EV) =
      (LinearMap.range X).map (d1b_euclid V).toLinearMap := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨d1b_euclid V w, by simp [PeriodDomainGeometryGeo_theta_apply]⟩

/-- The projection onto the image of a subspace under an invertible endomorphism. -/
theorem PeriodDomainGeometryGeo_proj_map {g h : Module.End ℂ (ℂ ⊗[ℚ] V)} (hgh : h * g = 1)
    (hhg : g * h = 1) (W : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    d1b_proj (W.map g) =
      (PeriodDomainGeometryGeo_theta V g * d1b_proj W * PeriodDomainGeometryGeo_theta V h) *
        Ring.inverse (PeriodDomainGeometryGeo_idemOp
          (PeriodDomainGeometryGeo_theta V g * d1b_proj W * PeriodDomainGeometryGeo_theta V h)) := by
  set P := PeriodDomainGeometryGeo_theta V g * d1b_proj W * PeriodDomainGeometryGeo_theta V h
  have hth : PeriodDomainGeometryGeo_theta V h * PeriodDomainGeometryGeo_theta V g = 1 := by
    rw [← map_mul, hgh, map_one]
  have hW : d1b_proj W * d1b_proj W = d1b_proj W :=
    (Submodule.isIdempotentElem_starProjection _).eq
  have hP : P * P = P := by
    calc P * P = PeriodDomainGeometryGeo_theta V g * (d1b_proj W *
          (PeriodDomainGeometryGeo_theta V h * PeriodDomainGeometryGeo_theta V g) * d1b_proj W) *
          PeriodDomainGeometryGeo_theta V h := by simp only [P, mul_assoc]
      _ = P := by rw [hth, mul_one, hW]
  have hhg' : ∀ x, PeriodDomainGeometryGeo_theta V h (PeriodDomainGeometryGeo_theta V g x) = x :=
    fun x ↦ by rw [← ContinuousLinearMap.mul_apply, hth, ContinuousLinearMap.one_apply]
  rw [← PeriodDomainGeometryGeo_starProjection_range hP]
  unfold d1b_proj
  congr 1
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨PeriodDomainGeometryGeo_theta V g (d1b_euclid V w), ?_⟩
    have hw' : d1b_euclid V w ∈ W.map (d1b_euclid V).toLinearMap := ⟨w, hw, rfl⟩
    change P (PeriodDomainGeometryGeo_theta V g (d1b_euclid V w)) = d1b_euclid V (g w)
    simp only [P, ContinuousLinearMap.mul_apply, hhg']
    rw [d1b_proj, Submodule.starProjection_eq_self_iff.mpr hw', PeriodDomainGeometryGeo_theta_apply,
      LinearEquiv.symm_apply_apply]
  · rintro ⟨u, rfl⟩
    have hmem := Submodule.starProjection_apply_mem (W.map (d1b_euclid V).toLinearMap)
      (PeriodDomainGeometryGeo_theta V h u)
    obtain ⟨w, hw, hwe⟩ := hmem
    refine ⟨g w, ⟨w, hw, rfl⟩, ?_⟩
    change d1b_euclid V (g w) = P u
    simp only [P, ContinuousLinearMap.mul_apply]
    rw [d1b_proj, ← hwe, PeriodDomainGeometryGeo_theta_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]

theorem PeriodDomainGeometryGeo_expNil_zero :
    e1_expNil (0 : Module.End ℂ (ℂ ⊗[ℚ] V)) = 1 := by
  rcases Nat.eq_zero_or_pos (finrank ℂ (ℂ ⊗[ℚ] V)) with h | h
  · have : Subsingleton (ℂ ⊗[ℚ] V) := Module.finrank_zero_iff.mp h
    exact Subsingleton.elim _ _
  · unfold e1_expNil
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [zero_pow hj])
      (fun h0 ↦ absurd (Finset.mem_range.mpr h) h0)]
    simp

theorem PeriodDomainGeometryGeo_expNil_neg_mul {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : IsNilpotent X) : e1_expNil (-X) * e1_expNil X = 1 := by
  rw [← LimitMixedHodgeTop2.expNil_add_of_commute ((Commute.refl X).neg_left) hX.neg hX,
    neg_add_cancel, PeriodDomainGeometryGeo_expNil_zero]

theorem PeriodDomainGeometryGeo_expNil_mul_neg {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : IsNilpotent X) : e1_expNil X * e1_expNil (-X) = 1 := by
  rw [← LimitMixedHodgeTop2.expNil_add_of_commute ((Commute.refl X).neg_right) hX hX.neg,
    add_neg_cancel, PeriodDomainGeometryGeo_expNil_zero]

theorem PeriodDomainGeometryGeo_continuous_theta_expNil {X : Type*} [TopologicalSpace X]
    {A : X → Module.End ℂ (ℂ ⊗[ℚ] V)} (hA : Continuous fun x ↦ PeriodDomainGeometryGeo_theta V (A x)) :
    Continuous fun x ↦ PeriodDomainGeometryGeo_theta V (e1_expNil (A x)) := by
  simp only [PeriodDomainGeometryGeo_theta_expNil]
  exact continuous_finsetSum _ fun j _ ↦ Continuous.const_smul (hA.pow j) ((j.factorial : ℂ)⁻¹)

/-- **Continuity of the cell map.** -/
theorem PeriodDomainGeometryGeo_continuous_cell {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {C : d1b_Flag V} (hC : C ∈ d1b_CompactDual n Q f) (G₀ : d1b_Flag V) :
    Continuous fun Y : d1b_nilCoord Q C ↦ d1b_cell G₀ (Y : _) := by
  have hnil : ∀ Y : d1b_nilCoord Q C, IsNilpotent ((d1b_endCoord V).symm (Y : MatV)) := by
    rintro ⟨_, X, hX, rfl⟩
    simpa using PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 X hX.2
  have hX : Continuous fun Y : d1b_nilCoord Q C ↦
      PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm (Y : MatV)) :=
    PeriodDomainGeometryGeo_continuous_theta_endCoord.comp continuous_subtype_val
  have hXn : Continuous fun Y : d1b_nilCoord Q C ↦
      PeriodDomainGeometryGeo_theta V (-(d1b_endCoord V).symm (Y : MatV)) := by
    simp only [map_neg]; exact hX.neg
  refine continuous_induced_rng.mpr (continuous_pi fun p ↦ ?_)
  set T : d1b_nilCoord Q C → (EV →L[ℂ] EV) := fun Y ↦
    PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (Y : MatV))) *
      d1b_proj (G₀ p) * PeriodDomainGeometryGeo_theta V (e1_expNil (-(d1b_endCoord V).symm (Y : MatV)))
  have hT : Continuous T :=
    ((PeriodDomainGeometryGeo_continuous_theta_expNil hX).mul continuous_const).mul
      (PeriodDomainGeometryGeo_continuous_theta_expNil hXn)
  have hidem : ∀ Y, T Y * T Y = T Y := by
    intro Y
    set A := PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (Y : MatV)))
    set B := PeriodDomainGeometryGeo_theta V (e1_expNil (-(d1b_endCoord V).symm (Y : MatV)))
    have h1 : B * A = 1 := by
      rw [← map_mul, PeriodDomainGeometryGeo_expNil_neg_mul (hnil Y), map_one]
    have hW : d1b_proj (G₀ p) * d1b_proj (G₀ p) = d1b_proj (G₀ p) :=
      (Submodule.isIdempotentElem_starProjection _).eq
    have hTY : T Y = A * d1b_proj (G₀ p) * B := rfl
    rw [hTY]
    calc A * d1b_proj (G₀ p) * B * (A * d1b_proj (G₀ p) * B) =
        A * (d1b_proj (G₀ p) * (B * A) * d1b_proj (G₀ p)) * B := by simp only [mul_assoc]
      _ = A * d1b_proj (G₀ p) * B := by rw [h1, mul_one, hW]
  have heq : (fun Y : d1b_nilCoord Q C ↦ d1b_flagEmbedding V (d1b_cell G₀ (Y : _)) p) =
      fun Y ↦ T Y * Ring.inverse (PeriodDomainGeometryGeo_idemOp (T Y)) := by
    funext Y
    exact PeriodDomainGeometryGeo_proj_map (PeriodDomainGeometryGeo_expNil_neg_mul (hnil Y))
      (PeriodDomainGeometryGeo_expNil_mul_neg (hnil Y)) (G₀ p)
  show Continuous fun Y : d1b_nilCoord Q C ↦ d1b_flagEmbedding V (d1b_cell G₀ (Y : _)) p
  rw [heq]
  exact PeriodDomainGeometryGeo_continuous_starProjection_idem hT hidem

/-- Projections along subspaces in Euclidean coordinates. -/
theorem PeriodDomainGeometryGeo_theta_projection {U K : Submodule ℂ (ℂ ⊗[ℚ] V)} (h : IsCompl U K) :
    PeriodDomainGeometryGeo_theta V (U.projection K h) =
      d1b_proj U * Ring.inverse (PeriodDomainGeometryGeo_complOp
        (K.map (d1b_euclid V).toLinearMap) (d1b_proj U)) *
        ((1 : EV →L[ℂ] EV) - (K.map (d1b_euclid V).toLinearMap).starProjection) := by
  have h' : IsCompl (U.map (d1b_euclid V).toLinearMap) (K.map (d1b_euclid V).toLinearMap) :=
    Submodule.isCompl_map (d1b_euclid V) h
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, d1b_proj,
    ← PeriodDomainGeometryGeo_projection_eq h', PeriodDomainGeometryGeo_theta_apply]
  set w := (d1b_euclid V).symm v
  have hw : w = U.projection K h w + (w - U.projection K h w) := by abel
  have ha : U.projection K h w ∈ U := Submodule.projection_apply_mem _ _
  have hb : w - U.projection K h w ∈ K := by
    have := Submodule.projection_apply_mem h.symm w
    rwa [Submodule.projection_eq_self_sub_projection] at this
  have hv : v = d1b_euclid V (U.projection K h w) + d1b_euclid V (w - U.projection K h w) := by
    rw [← map_add, ← hw, LinearEquiv.apply_symm_apply]
  have ha' : d1b_euclid V (U.projection K h w) ∈ U.map (d1b_euclid V).toLinearMap :=
    ⟨_, ha, rfl⟩
  have hb' : d1b_euclid V (w - U.projection K h w) ∈ K.map (d1b_euclid V).toLinearMap :=
    ⟨_, hb, rfl⟩
  conv_rhs => rw [hv]
  rw [map_add, Submodule.projection_apply_of_mem_left h' ha',
    Submodule.projection_apply_of_mem_right h' hb', add_zero]

end Transport

section Embedding0

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ} {G₀ C : d1b_Flag V}

theorem PeriodDomainGeometryGeo_theta_cellMap {G : d1b_Flag V} (ho : d1b_IsOpposite n G₀ C)
    (hoG : d1b_IsOpposite n G C) (a : ℤ) (L : ℕ) :
    PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_cellMap ho hoG a L) =
      ∑ k ∈ Finset.range L, PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_oppProj hoG (a + k)) *
        PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k)) := by
  unfold PeriodDomainGeometryGeo_cellMap
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_mul]
  rfl

/-- The exponential of a map raising `C` lowers `C` by one step after subtracting `1`. -/
theorem PeriodDomainGeometryGeo_expNil_sub_one_mem (hC : C ∈ d1b_CompactDual n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)} (hX : ∀ q, ∀ x ∈ C q, X x ∈ C (q + 1)) (q : ℤ)
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ C q) : (e1_expNil X - 1) x ∈ C (q + 1) := by
  have hnil := PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 X hX
  rw [PeriodDomainGeometryGeo_expNil_eq_one_add_mul hnil, add_sub_cancel_left, Module.End.mul_apply]
  apply hX
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  exact hC.1.antitone (by omega) (PeriodDomainGeometryGeo_pow_maps C X hX i q x hx)

end Embedding0

section Embedding

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ} {G₀ C : d1b_Flag V}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

variable (n Q f C) in
/-- The flags of the compact dual opposite to `C`.
Source: Borel--Tits, Publ. Math. IHES 27 (1965), §4 (the open cell of flags opposite to a given one). -/
def PeriodDomainGeometryGeo_oppSet : Set (d1b_Flag V) :=
  {G | G ∈ d1b_CompactDual n Q f ∧ d1b_IsOpposite n G C}

example (C : d1b_Flag V) : Set (d1b_Flag V) := PeriodDomainGeometryGeo_oppSet n Q f C

/-- The chart: the logarithm of the cell map, in matrix coordinates.
Source: Borel--Tits, Publ. Math. IHES 27 (1965), §4; Carlson--Müller-Stach--Peters, §4.3 (charts of the compact dual). -/
def PeriodDomainGeometryGeo_chart (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) {a : ℤ} {L : ℕ}
    (ha : G₀ a = ⊤) (hcL : G₀ (a + L) = ⊥) (G : PeriodDomainGeometryGeo_oppSet n Q f C) :
    d1b_nilCoord Q C :=
  ⟨d1b_endCoord V (e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho G.2.2 a L)),
    Submodule.mem_map_of_mem (PeriodDomainGeometryGeo_cellMap_spec hC h₀ ho G.2.1 G.2.2 ha hcL).1⟩

example (hC : C ∈ d1b_CompactDual n Q f) (h₀ : G₀ ∈ d1b_CompactDual n Q f)
    (ho : d1b_IsOpposite n G₀ C) {a : ℤ} (ha : G₀ a = ⊤) (hcL : G₀ (a + ((0 : ℕ) : ℤ)) = ⊥)
    (G : PeriodDomainGeometryGeo_oppSet n Q f C) : d1b_nilCoord Q C :=
  PeriodDomainGeometryGeo_chart hC h₀ ho ha hcL G

theorem PeriodDomainGeometryGeo_continuous_chart (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) {a : ℤ} {L : ℕ}
    (ha : G₀ a = ⊤) (hcL : G₀ (a + L) = ⊥) :
    Continuous (PeriodDomainGeometryGeo_chart hC h₀ ho ha hcL) := by
  refine Continuous.subtype_mk ?_ _
  set S := PeriodDomainGeometryGeo_oppSet n Q f C
  -- the oblique projections
  have hF : ∀ r : ℤ, Continuous fun G : S ↦
      PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_oppProj G.2.2 r) := by
    intro r
    have hP : Continuous fun G : S ↦ d1b_proj ((G : d1b_Flag V) r) :=
      (PeriodDomainGeometryGeo_continuous_proj r).comp continuous_subtype_val
    have heq : (fun G : S ↦ PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_oppProj G.2.2 r)) =
        fun G : S ↦ d1b_proj ((G : d1b_Flag V) r) * Ring.inverse (PeriodDomainGeometryGeo_complOp
          ((C (n - r + 1)).map (d1b_euclid V).toLinearMap) (d1b_proj ((G : d1b_Flag V) r))) *
          ((1 : EV →L[ℂ] EV) - ((C (n - r + 1)).map (d1b_euclid V).toLinearMap).starProjection) := by
      funext G
      exact PeriodDomainGeometryGeo_theta_projection (G.2.2 r)
    rw [heq]
    refine continuous_iff_continuousAt.mpr fun G ↦ ?_
    exact PeriodDomainGeometryGeo_continuousAt_oblique hP _
      ((PeriodDomainGeometryGeo_isCompl_iff_proj _ _).mp (G.2.2 r))
  have hg : Continuous fun G : S ↦
      PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_cellMap ho G.2.2 a L) := by
    simp only [PeriodDomainGeometryGeo_theta_cellMap]
    exact continuous_finsetSum _ fun k _ ↦ (hF _).mul continuous_const
  have hlog : Continuous fun G : S ↦ PeriodDomainGeometryGeo_theta V
      (e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho G.2.2 a L)) := by
    simp only [PeriodDomainGeometryGeo_theta_logUnipotent]
    exact continuous_finsetSum _ fun j _ ↦
      Continuous.const_smul (Continuous.pow (hg.sub continuous_const) (j + 1))
        ((-1 : ℂ) ^ j / (j + 1))
  have := PeriodDomainGeometryGeo_continuous_endCoord_theta_symm.comp hlog
  simpa [Function.comp_def] using this

/-- **The cell map is a topological embedding.** -/
theorem PeriodDomainGeometryGeo_isEmbedding_cell (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) :
    IsEmbedding fun Y : d1b_nilCoord Q C ↦ d1b_cell G₀ (Y : _) := by
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc⟩ := h₀.1.separated
  have hcL : G₀ (a + (c - a).toNat) = ⊥ := eq_bot_iff.mpr (hc ▸ h₀.1.antitone (by omega))
  set S := PeriodDomainGeometryGeo_oppSet n Q f C
  have hX : ∀ Y : d1b_nilCoord Q C, (d1b_endCoord V).symm (Y : MatV) ∈ d1b_nil Q C := by
    rintro ⟨_, X, hX, rfl⟩
    simpa using hX
  have hmem : ∀ Y : d1b_nilCoord Q C, d1b_cell G₀ (Y : _) ∈ S := fun Y ↦
    ⟨PeriodDomainGeometryGeo_cell_mem hC h₀ (hX Y), PeriodDomainGeometryGeo_cell_isOpposite hC ho (hX Y)⟩
  let Φ : d1b_nilCoord Q C → S := fun Y ↦ ⟨d1b_cell G₀ (Y : _), hmem Y⟩
  have hΦ : Continuous Φ :=
    (PeriodDomainGeometryGeo_continuous_cell hC G₀).subtype_mk _
  have hleft : Function.LeftInverse (PeriodDomainGeometryGeo_chart hC h₀ ho ha hcL) Φ := by
    intro Y
    apply Subtype.ext
    set X := (d1b_endCoord V).symm (Y : MatV)
    have hnil : IsNilpotent X := PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 X (hX Y).2
    have huniq := PeriodDomainGeometryGeo_cellMap_unique hC h₀ ho (Φ Y).2.2 ha hcL (e1_expNil X)
      (fun q x hx ↦ ?_) (fun p x hx ↦ ⟨x, hx, rfl⟩)
    · show d1b_endCoord V (e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho (Φ Y).2.2 a _)) = _
      rw [← huniq, PeriodDomainGeometryGeo_logUnipotent_expNil hnil]
      simp [X]
    · exact PeriodDomainGeometryGeo_expNil_sub_one_mem hC (hX Y).2 q hx
  exact IsEmbedding.subtypeVal.comp (hleft.isEmbedding
    (PeriodDomainGeometryGeo_continuous_chart hC h₀ ho ha hcL) hΦ)

end Embedding

end HodgeLean.Foundations.Program
