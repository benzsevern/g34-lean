module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoCont
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoTransitive

@[expose] public section

noncomputable section
open Module Set Filter Topology
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- The real infinitesimal isometry associated to a lower Hodge endomorphism.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3. -/
def PeriodDomainGeometryAst_realLift (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    Module.End ℂ (ℂ ⊗[ℚ] V) := X + PeriodDomainGeometryGeo_conjMap X

/-- The real chart velocity, expressed as an endomorphism.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3. -/
def PeriodDomainGeometryAst_velocity (Q : LinearMap.BilinForm ℚ V)
    (γ : ℝ → d1b_Flag V) (t : ℝ) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  (d1b_endCoord V).symm (derivWithin
    (fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s)).1) (Icc 0 1) t)

theorem PeriodDomainGeometryAst_velocity_mem {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {γ : ℝ → d1b_Flag V} (hγ : d1b_IsAdmissible n Q f γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PeriodDomainGeometryAst_velocity Q γ t ∈ d1b_nil Q (d1b_conj (γ t)) := by
  have hd := ((hγ.2.2 t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have hm := PeriodDomainGeometryGeo_derivWithin_mem
    ((d1b_nilCoord Q (d1b_conj (γ t))).restrictScalars ℝ) ht hd
    (Filter.Eventually.of_forall fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s)).2)
  obtain ⟨X, hX, hXY⟩ := hm
  unfold PeriodDomainGeometryAst_velocity
  rw [← hXY, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact hX

open scoped InnerProductSpace Matrix in
theorem PeriodDomainGeometryFS_gram_adjoint {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E) (X : E →ₗ[ℂ] E) :
    (Matrix.of fun i j ↦ inner ℂ (b i) (b j)) * LinearMap.toMatrix b b X.adjoint =
      (LinearMap.toMatrix b b X)ᴴ * (Matrix.of fun i j ↦ inner ℂ (b i) (b j)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    LinearMap.toMatrix_apply]
  calc
    (∑ k, inner ℂ (b i) (b k) * b.repr (X.adjoint (b j)) k) =
        inner ℂ (b i) (X.adjoint (b j)) := by
      conv_rhs => rw [← b.sum_repr (X.adjoint (b j)), inner_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [inner_smul_right]
      ring
    _ = inner ℂ (X (b i)) (b j) := LinearMap.adjoint_inner_right X _ _
    _ = ∑ k, star (b.repr (X (b i)) k) * inner ℂ (b k) (b j) := by
      conv_lhs => rw [← b.sum_repr (X (b i))]
      simp only [sum_inner, inner_smul_left, starRingEnd_apply]

open scoped InnerProductSpace in
theorem PeriodDomainGeometryFS_apply_sq_le_trace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (X : E →ₗ[ℂ] E) (x : E) :
    ‖X x‖ ^ 2 ≤ (LinearMap.trace ℂ E (X.adjoint * X)).re * ‖x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℂ E
  have ht : (LinearMap.trace ℂ E (X.adjoint * X)).re = ∑ i, ‖X (b i)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Module.End.mul_apply, LinearMap.adjoint_inner_right]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (X (b i))).symm
  rw [ht]
  have hex : X x = ∑ i, (b.repr x i) • X (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul]
  have hn : ‖X x‖ ≤ ∑ i, ‖b.repr x i‖ * ‖X (b i)‖ := by
    rw [hex]
    simpa only [norm_smul] using norm_sum_le Finset.univ (fun i ↦ (b.repr x i) • X (b i))
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ ‖b.repr x i‖) (fun i ↦ ‖X (b i)‖)
  have hc : (∑ i, ‖b.repr x i‖ ^ 2) = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  rw [hc, mul_comm] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs

theorem PeriodDomainGeometryFS_hodgeForm_herm {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (x y : ℂ ⊗[ℚ] V) :
    d1b_hodgeForm n Q G y x = star (d1b_hodgeForm n Q G x y) := by
  classical
  obtain ⟨c, hc⟩ := hG.1.hodge.separated
  have hx := PeriodDomainGeometryGeo_sum_hodgeProj hG hc x
  have hy := PeriodDomainGeometryGeo_sum_hodgeProj hG hc y
  conv_lhs => rw [← hx, ← hy]
  conv_rhs => rw [← hx, ← hy]
  simp only [d1b_hodgeForm, map_sum, LinearMap.sum_apply, star_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro r hr
  have hxp := PeriodDomainGeometryGeo_hodgeProj_mem hG p x
  have hyr := PeriodDomainGeometryGeo_hodgeProj_mem hG r y
  change d1b_hodgeForm n Q G (d1b_hodgeProj n G r y) (d1b_hodgeProj n G p x) =
    star (d1b_hodgeForm n Q G (d1b_hodgeProj n G p x) (d1b_hodgeProj n G r y))
  by_cases hpr : p = r
  · subst r
    simp only [d1b_hodgeForm, PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hG p hxp,
      PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hG p hyr,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact PeriodDomainGeometryGeo_hform_herm hG.1.symm p _ _
  · rw [PeriodDomainGeometryGeo_hodgeForm_eq_zero_of_mem_ne n Q f hG hpr hxp hyr,
      PeriodDomainGeometryGeo_hodgeForm_eq_zero_of_mem_ne n Q f hG (Ne.symm hpr) hyr hxp,
      star_zero]

def PeriodDomainGeometryFS_innerCore {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    InnerProductSpace.Core ℂ (ℂ ⊗[ℚ] V) where
  inner x y := d1b_hodgeForm n Q G y x
  conj_inner_symm x y := (PeriodDomainGeometryFS_hodgeForm_herm hG x y).symm
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · simp [hx, d1b_hodgeForm]
    · exact (PeriodDomainGeometryGeo_hodgeNormSq_pos n Q f hG hx).le
  add_left x y z := by simp only [d1b_hodgeForm, map_add]
  smul_left x y r := by
    simp only [d1b_hodgeForm, map_smulₛₗ, map_smul, smul_eq_mul, RingHom.id_apply]
  definite x hx := by
    by_contra hne
    have hp := PeriodDomainGeometryGeo_hodgeNormSq_pos n Q f hG hne
    simp only [d1b_hodgeNormSq, hx, Complex.zero_re, lt_self_iff_false] at hp

theorem PeriodDomainGeometryFS_weil_sigma {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (x : ℂ ⊗[ℚ] V) :
    d1b_weil n G (sigmaQ V x) = sigmaQ V (d1b_weil n G x) := by
  classical
  obtain ⟨c, hc⟩ := hG.1.hodge.separated
  rw [← PeriodDomainGeometryGeo_sum_hodgeProj hG hc x]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hx := PeriodDomainGeometryGeo_hodgeProj_mem hG p x
  have hs : sigmaQ V (d1b_hodgeProj n G p x) ∈ d1_hodgePiece n G (n - p, n - (n - p)) := by
    rw [show n - (n - p) = p by omega, ← d1_hodgePiece_conj n G p (n - p)]
    exact ⟨_, hx, rfl⟩
  rw [PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hG (n - p) hs,
    PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hG p hx, map_smulₛₗ]
  congr 1
  simp only [Iexp, map_zpow₀, Complex.conj_I, ← Complex.inv_I, inv_zpow']
  congr 1
  omega

theorem PeriodDomainGeometryFS_hodgeForm_sigma {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (x y : ℂ ⊗[ℚ] V) :
    d1b_hodgeForm n Q G (sigmaQ V x) (sigmaQ V y) =
      star (d1b_hodgeForm n Q G x y) := by
  unfold d1b_hodgeForm
  rw [PeriodDomainGeometryFS_weil_sigma hG, d1hs_baseChange_sigmaQ]
  rfl

theorem PeriodDomainGeometryFS_hodgeForm_apply_bound {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) (x : ℂ ⊗[ℚ] V) :
    ‖d1b_hodgeForm n Q G (X x) x‖ ≤
      Real.sqrt (d1b_gsNormSq n Q G X) * d1b_hodgeNormSq n Q G x := by
  classical
  letI c : InnerProductSpace.Core ℂ (ℂ ⊗[ℚ] V) := PeriodDomainGeometryFS_innerCore hG
  letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := ℂ ⊗[ℚ] V)
  letI := InnerProductSpace.ofCore c.toCore
  let b := Module.finBasis ℂ (ℂ ⊗[ℚ] V)
  let N := (d1b_gram n Q G).transpose
  let A := LinearMap.toMatrix b b X
  have hdet : IsUnit N.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_transpose]
    exact PeriodDomainGeometryGeo_det_gram_ne_zero hG
  have hgram : N * LinearMap.toMatrix b b X.adjoint = A.conjTranspose * N :=
    PeriodDomainGeometryFS_gram_adjoint b X
  have hmat : LinearMap.toMatrix b b X.adjoint = N⁻¹ * A.conjTranspose * N := by
    calc
      _ = N⁻¹ * (N * LinearMap.toMatrix b b X.adjoint) :=
        (Matrix.nonsing_inv_mul_cancel_left N _ hdet).symm
      _ = _ := by rw [hgram, Matrix.mul_assoc]
  have ht : d1b_gsNormSq n Q G X =
      (LinearMap.trace ℂ (ℂ ⊗[ℚ] V) (X.adjoint * X)).re := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul, hmat]
    rfl
  have hn : d1b_hodgeNormSq n Q G x = ‖x‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hb := PeriodDomainGeometryFS_apply_sq_le_trace X x
  rw [← ht] at hb
  by_cases hx : x = 0
  · subst x
    simp [d1b_hodgeNormSq, d1b_hodgeForm]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg : 0 ≤ d1b_gsNormSq n Q G X :=
    nonneg_of_mul_nonneg_left ((sq_nonneg ‖X x‖).trans hb) (sq_pos_of_pos hxpos)
  have hop : ‖X x‖ ≤ Real.sqrt (d1b_gsNormSq n Q G X) * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hg]
    exact hb
  have hi : ‖d1b_hodgeForm n Q G (X x) x‖ ≤ ‖x‖ * ‖X x‖ :=
    norm_inner_le_norm x (X x)
  rw [hn]
  calc
    _ ≤ ‖x‖ * ‖X x‖ := hi
    _ ≤ ‖x‖ * (Real.sqrt (d1b_gsNormSq n Q G X) * ‖x‖) :=
      mul_le_mul_of_nonneg_left hop (norm_nonneg x)
    _ = _ := by ring

theorem PeriodDomainGeometryFS_hodgeForm_pair_bound {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) (x y : ℂ ⊗[ℚ] V)
    (hy : d1b_hodgeNormSq n Q G y = d1b_hodgeNormSq n Q G x) :
    ‖d1b_hodgeForm n Q G (X x) y‖ ≤
      Real.sqrt (d1b_gsNormSq n Q G X) * d1b_hodgeNormSq n Q G x := by
  classical
  letI c : InnerProductSpace.Core ℂ (ℂ ⊗[ℚ] V) := PeriodDomainGeometryFS_innerCore hG
  letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := ℂ ⊗[ℚ] V)
  letI := InnerProductSpace.ofCore c.toCore
  let b := Module.finBasis ℂ (ℂ ⊗[ℚ] V)
  let N := (d1b_gram n Q G).transpose
  let A := LinearMap.toMatrix b b X
  have hdet : IsUnit N.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_transpose]
    exact PeriodDomainGeometryGeo_det_gram_ne_zero hG
  have hgram : N * LinearMap.toMatrix b b X.adjoint = A.conjTranspose * N :=
    PeriodDomainGeometryFS_gram_adjoint b X
  have hmat : LinearMap.toMatrix b b X.adjoint = N⁻¹ * A.conjTranspose * N := by
    calc
      _ = N⁻¹ * (N * LinearMap.toMatrix b b X.adjoint) :=
        (Matrix.nonsing_inv_mul_cancel_left N _ hdet).symm
      _ = _ := by rw [hgram, Matrix.mul_assoc]
  have ht : d1b_gsNormSq n Q G X =
      (LinearMap.trace ℂ (ℂ ⊗[ℚ] V) (X.adjoint * X)).re := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul, hmat]
    rfl
  have hn : d1b_hodgeNormSq n Q G x = ‖x‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hny : ‖y‖ = ‖x‖ := by
    have hny : d1b_hodgeNormSq n Q G y = ‖y‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
    rw [hn, hny] at hy
    exact (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp hy
  have hb := PeriodDomainGeometryFS_apply_sq_le_trace X x
  rw [← ht] at hb
  by_cases hx : x = 0
  · subst x
    simp [d1b_hodgeNormSq, d1b_hodgeForm]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg : 0 ≤ d1b_gsNormSq n Q G X :=
    nonneg_of_mul_nonneg_left ((sq_nonneg ‖X x‖).trans hb) (sq_pos_of_pos hxpos)
  have hop : ‖X x‖ ≤ Real.sqrt (d1b_gsNormSq n Q G X) * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hg]
    exact hb
  have hi : ‖d1b_hodgeForm n Q G (X x) y‖ ≤ ‖x‖ * ‖X x‖ :=
    by
      have hi : ‖d1b_hodgeForm n Q G (X x) y‖ ≤ ‖y‖ * ‖X x‖ :=
        norm_inner_le_norm y (X x)
      rwa [hny] at hi
  rw [hn]
  calc
    _ ≤ ‖x‖ * ‖X x‖ := hi
    _ ≤ ‖x‖ * (Real.sqrt (d1b_gsNormSq n Q G X) * ‖x‖) :=
      mul_le_mul_of_nonneg_left hop (norm_nonneg x)
    _ = _ := by ring

theorem PeriodDomainGeometryFS_moving_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {T S P : ℝ → E →L[ℂ] E} {T' S' : E →L[ℂ] E} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hT : HasDerivWithinAt T T' s t) (hS : HasDerivWithinAt S S' s t)
    (hT0 : T t = 1) (hS0 : S t = 1)
    (hP : ∀ᶠ w in 𝓝[s] t,
      P w * (T w * P t + S w * (1 - P t)) = T w * P t) :
    HasDerivWithinAt P (T' * P t - P t * (T' * P t + S' * (1 - P t))) s t := by
  let R := fun w ↦ T w * P t + S w * (1 - P t)
  have hR : HasDerivWithinAt R (T' * P t + S' * (1 - P t)) s t :=
    (hT.mul_const _).add (hS.mul_const _)
  have hR0 : R t = 1 := by simp [R, hT0, hS0]
  have hI : HasDerivWithinAt (fun w ↦ Ring.inverse (R w))
      (-(T' * P t + S' * (1 - P t))) s t := by
    have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℂ] E)ˣ)
    rw [Units.val_one, ← hR0] at hi
    have h := hi.comp_hasDerivWithinAt t hR
    simpa only [inv_one, Units.val_one, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, one_mul, mul_one, Function.comp_def] using h
  have hd := (hT.mul_const (P t)).mul hI
  have hunit : ∀ᶠ w in 𝓝[s] t, IsUnit (R w) :=
    hR.continuousWithinAt.eventually (Units.isOpen.mem_nhds (hR0 ▸ isUnit_one))
  have he : P =ᶠ[𝓝[s] t] fun w ↦ (T w * P t) * Ring.inverse (R w) := by
    filter_upwards [hunit, hP] with w hw hp
    exact (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hw).mpr hp
  have hd' := hd.congr_of_eventuallyEq he (he.self_of_nhdsWithin ht)
  convert hd' using 1
  rw [hR0, Ring.inverse_one, hT0, one_mul, mul_one, mul_neg, sub_eq_add_neg]

local notation "FSE" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

def PeriodDomainGeometryFS_conjE : (FSE →L[ℂ] FSE) →ₗ[ℝ] (FSE →L[ℂ] FSE) where
  toFun T := PeriodDomainGeometryGeo_theta V
    (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm T))
  map_add' T S := by
    have hc : PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm (T + S)) =
        PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm T) +
        PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm S) := by
      rw [map_add]
      apply LinearMap.ext
      intro x
      simp only [PeriodDomainGeometryGeo_conjMap_apply, LinearMap.add_apply, map_add]
    exact (congrArg (PeriodDomainGeometryGeo_theta V) hc).trans (map_add _ _ _)
  map_smul' r T := by
    have hθ : (PeriodDomainGeometryGeo_theta V).symm (r • T) =
        (r : ℂ) • (PeriodDomainGeometryGeo_theta V).symm T := by
      rw [show r • T = (r : ℂ) • T from (Complex.coe_smul r T).symm, map_smul]
    rw [hθ]
    have hc : PeriodDomainGeometryGeo_conjMap ((r : ℂ) • (PeriodDomainGeometryGeo_theta V).symm T) =
        (r : ℂ) • PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm T) := by
      apply LinearMap.ext
      intro x
      change sigmaQ V ((r : ℂ) • (((PeriodDomainGeometryGeo_theta V).symm T) (sigmaQ V x))) =
        (r : ℂ) • sigmaQ V (((PeriodDomainGeometryGeo_theta V).symm T) (sigmaQ V x))
      rw [map_smulₛₗ, Complex.conj_ofReal]
    rw [hc, map_smul]
    exact Complex.coe_smul r _

theorem PeriodDomainGeometryFS_obl_projection {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) (p : ℤ) :
    PeriodDomainGeometryGeo_obl Q G p = PeriodDomainGeometryGeo_theta V
      ((G p).projection ((G (n - p + 1)).map (sigmaQ V)) (hG.1.hodge.isCompl p)) := by
  have hG' := PeriodDomainGeometryGeo_mem_compactDual hG
  have hc : IsCompl (G p) (((Q.baseChange ℂ).orthogonal (G p)).map (sigmaQ V)) := by
    rw [PeriodDomainGeometryGeo_orth_eq hG' p]
    exact hG.1.hodge.isCompl p
  simpa only [PeriodDomainGeometryGeo_obl, PeriodDomainGeometryGeo_orth_eq hG' p] using
    (PeriodDomainGeometryGeo_theta_hodgeProjection Q hc).symm

theorem PeriodDomainGeometryFS_obl_deriv {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {γ : ℝ → d1b_Flag V} (hγ : d1b_IsAdmissible n Q f γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : ℤ) :
    HasDerivWithinAt (fun s ↦ PeriodDomainGeometryGeo_obl Q (γ s) p)
      (PeriodDomainGeometryGeo_theta V
          (PeriodDomainGeometryAst_realLift (PeriodDomainGeometryAst_velocity Q γ t)) *
        PeriodDomainGeometryGeo_obl Q (γ t) p -
        PeriodDomainGeometryGeo_obl Q (γ t) p * PeriodDomainGeometryGeo_theta V
          (PeriodDomainGeometryAst_realLift (PeriodDomainGeometryAst_velocity Q γ t)))
      (Icc 0 1) t := by
  classical
  let e := d1b_euclid V
  let θ := PeriodDomainGeometryGeo_theta V
  let X := PeriodDomainGeometryAst_velocity Q γ t
  let Y := fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s)).1
  let T := fun s ↦ PeriodDomainGeometryGeo_expOp V (Y s)
  let J := LinearMap.toContinuousLinearMap (PeriodDomainGeometryFS_conjE (V := V))
  let S := fun s ↦ J (T s)
  let P := fun s ↦ PeriodDomainGeometryGeo_obl Q (γ s) p
  let π := ((γ t) p).projection (((γ t) (n - p + 1)).map (sigmaQ V))
    ((hγ.1 t ht).1.hodge.isCompl p)
  have hPt : P t = θ π := PeriodDomainGeometryFS_obl_projection (hγ.1 t ht) p
  obtain ⟨hcell, hY0⟩ := PeriodDomainGeometryGeo_curve_chart hγ ht
  have hdY : HasDerivWithinAt Y (derivWithin Y (Icc 0 1) t) (Icc 0 1) t :=
    ((hγ.2.2 t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have hX := PeriodDomainGeometryAst_velocity_mem hγ ht
  have hnil : IsNilpotent X :=
    PeriodDomainGeometryGeo_isNilpotent_of_raises (d1b_conj (γ t))
      (PeriodDomainGeometryGeo_conj_mem (hγ.1 t ht)).1.1 X hX.2
  obtain ⟨D, hD, hDn⟩ := PeriodDomainGeometryGeo_hasFDerivAt_expOp_zero (V := V)
  have hD' : HasFDerivAt (PeriodDomainGeometryGeo_expOp V) D (Y t) := by
    rw [show Y t = 0 from hY0]
    exact hD
  have hT : HasDerivWithinAt T (θ X) (Icc 0 1) t := by
    have h := hD'.comp_hasDerivWithinAt t hdY
    rw [hDn _ hnil] at h
    exact h
  have hT0 : T t = 1 := by
    simp only [T, show Y t = 0 from hY0, PeriodDomainGeometryGeo_expOp, map_zero,
      PeriodDomainGeometryGeo_expNil_zero, map_one]
  have hS : HasDerivWithinAt S (θ (PeriodDomainGeometryGeo_conjMap X)) (Icc 0 1) t := by
    have h := J.hasFDerivAt.comp_hasDerivWithinAt t hT
    simpa only [S, J, θ, Function.comp_def, PeriodDomainGeometryFS_conjE, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.symm_apply_apply] using h
  have hS0 : S t = 1 := by
    change θ (PeriodDomainGeometryGeo_conjMap (θ.symm (T t))) = 1
    rw [hT0, map_one]
    have hc : PeriodDomainGeometryGeo_conjMap (1 : Module.End ℂ (ℂ ⊗[ℚ] V)) = 1 := by
      apply LinearMap.ext
      intro x
      exact sigmaQ_involutive V x
    rw [hc, map_one]
  have hP : ∀ᶠ s in 𝓝[Icc 0 1] t,
      P s * (T s * P t + S s * (1 - P t)) = T s * P t := by
    filter_upwards [hcell, self_mem_nhdsWithin] with s hs hsI
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    let B := e1_expNil ((d1b_endCoord V).symm (Y s))
    have hTapp (z : ℂ ⊗[ℚ] V) : T s (e z) = e (B z) := by
      simp only [T, PeriodDomainGeometryGeo_expOp, PeriodDomainGeometryGeo_theta_apply,
        show d1b_euclid V = e from rfl, LinearEquiv.symm_apply_apply]
      rfl
    have hSapp (z : ℂ ⊗[ℚ] V) : S s (e z) = e (sigmaQ V (B (sigmaQ V z))) := by
      change θ (PeriodDomainGeometryGeo_conjMap (θ.symm (T s))) (e z) = _
      change θ (PeriodDomainGeometryGeo_conjMap (θ.symm (θ B))) (e z) = _
      rw [AlgEquiv.symm_apply_apply, PeriodDomainGeometryGeo_theta_apply,
        show d1b_euclid V = e from rfl, LinearEquiv.symm_apply_apply]
      rfl
    have hPapp : P t (e x) = e (π x) := by
      rw [hPt, PeriodDomainGeometryGeo_theta_apply, show d1b_euclid V = e from rfl,
        LinearEquiv.symm_apply_apply]
    have hleft : B (π x) ∈ γ s p := by
      rw [← hs]
      exact ⟨π x, Submodule.projection_apply_mem _ _, rfl⟩
    have hright : sigmaQ V (B (sigmaQ V (x - π x))) ∈
        (γ s (n - p + 1)).map (sigmaQ V) := by
      obtain ⟨z, hz, heq⟩ := Submodule.sub_projection_mem
        ((hγ.1 t ht).1.hodge.isCompl p) x
      refine ⟨B (sigmaQ V (x - π x)), ?_, rfl⟩
      rw [← hs]
      refine ⟨sigmaQ V (x - π x), ?_, rfl⟩
      change sigmaQ V (x - π x) ∈ γ t (n - p + 1)
      rw [← heq, sigmaQ_involutive]
      exact hz
    simp only [mul_apply_eq_comp, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      one_apply_eq_self, hPapp, ← map_sub, hTapp, hSapp, map_add]
    rw [PeriodDomainGeometryGeo_obl_of_mem (hγ.1 s hsI) hleft,
      PeriodDomainGeometryGeo_obl_of_mem_conj (hγ.1 s hsI) hright, add_zero]
  have hd := PeriodDomainGeometryFS_moving_projection ht hT hS hT0 hS0 hP
  have hkeep (z : ℂ ⊗[ℚ] V) (hz : z ∈ γ t p) :
      PeriodDomainGeometryGeo_conjMap X z ∈ γ t p := by
    obtain ⟨w, hw, heq⟩ := hX.2 p (sigmaQ V z) ⟨z, hz, rfl⟩
    change sigmaQ V (X (sigmaQ V z)) ∈ γ t p
    rw [← heq, sigmaQ_involutive]
    exact (hγ.1 t ht).1.hodge.antitone (by omega) hw
  have hkill (z : ℂ ⊗[ℚ] V) (hz : z ∈ (γ t (n - p + 1)).map (sigmaQ V)) :
      X z ∈ (γ t (n - p + 1)).map (sigmaQ V) :=
    d1hs_map_sigmaQ_mono ((hγ.1 t ht).1.hodge.antitone (by omega))
      (hX.2 (n - p + 1) z hz)
  have hPX : P t * θ X = P t * θ X * P t := by
    rw [hPt]
    simp only [← map_mul]
    apply congrArg θ
    apply LinearMap.ext
    intro z
    have hz := Submodule.projection_apply_of_mem_right ((hγ.1 t ht).1.hodge.isCompl p)
      (hkill (z - π z) (Submodule.sub_projection_mem _ z))
    change π (X (z - π z)) = 0 at hz
    simpa only [map_sub, sub_eq_zero, Module.End.mul_apply] using hz
  have hPS : P t * θ (PeriodDomainGeometryGeo_conjMap X) * P t =
      θ (PeriodDomainGeometryGeo_conjMap X) * P t := by
    rw [hPt]
    simp only [← map_mul]
    apply congrArg θ
    apply LinearMap.ext
    intro z
    exact Submodule.projection_apply_of_mem_left _ (hkeep _ (Submodule.projection_apply_mem _ z))
  convert hd using 1
  change θ (X + PeriodDomainGeometryGeo_conjMap X) * P t -
    P t * θ (X + PeriodDomainGeometryGeo_conjMap X) = _
  rw [map_add]
  change (θ X + θ (PeriodDomainGeometryGeo_conjMap X)) * P t -
    P t * (θ X + θ (PeriodDomainGeometryGeo_conjMap X)) = _
  simp only [mul_add, add_mul, mul_sub, mul_one, ← mul_assoc, hPS, ← hPX]
  noncomm_ring

theorem PeriodDomainGeometryFS_realLift_lie {Q : LinearMap.BilinForm ℚ V}
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)} (hX : X ∈ d1b_lieAlg Q) :
    PeriodDomainGeometryAst_realLift X ∈ d1b_lieAlg Q := by
  have hc : PeriodDomainGeometryGeo_conjMap X ∈ d1b_lieAlg Q := by
    intro x y
    have h₁ : Q.baseChange ℂ (PeriodDomainGeometryGeo_conjMap X x) y =
        star (Q.baseChange ℂ (X (sigmaQ V x)) (sigmaQ V y)) := by
      simpa only [PeriodDomainGeometryGeo_conjMap_apply, sigmaQ_involutive, starRingEnd_apply] using
        d1hs_baseChange_sigmaQ Q (X (sigmaQ V x)) (sigmaQ V y)
    have h₂ : Q.baseChange ℂ x (PeriodDomainGeometryGeo_conjMap X y) =
        star (Q.baseChange ℂ (sigmaQ V x) (X (sigmaQ V y))) := by
      simpa only [PeriodDomainGeometryGeo_conjMap_apply, sigmaQ_involutive, starRingEnd_apply] using
        d1hs_baseChange_sigmaQ Q (sigmaQ V x) (X (sigmaQ V y))
    rw [h₁, h₂, ← star_add, hX, star_zero]
  exact (d1b_lieAlg Q).add_mem hX hc

theorem PeriodDomainGeometryFS_variation_pairing {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)} (hX : X ∈ d1b_lieAlg Q) (x : ℂ ⊗[ℚ] V) :
    (Q.baseChange ℂ
      ((PeriodDomainGeometryAst_realLift X * d1b_weil n G -
        d1b_weil n G * PeriodDomainGeometryAst_realLift X) x) (sigmaQ V x)).re =
      -2 * (d1b_hodgeForm n Q G (PeriodDomainGeometryAst_realLift X x) x).re := by
  have hs : PeriodDomainGeometryAst_realLift X (sigmaQ V x) =
      sigmaQ V (PeriodDomainGeometryAst_realLift X x) := by
    simp only [PeriodDomainGeometryAst_realLift, LinearMap.add_apply,
      PeriodDomainGeometryGeo_conjMap_apply, sigmaQ_involutive, map_add]
    rw [add_comm]
  have h := PeriodDomainGeometryFS_realLift_lie hX (d1b_weil n G x) (sigmaQ V x)
  rw [hs] at h
  have hh := congrArg Complex.re (PeriodDomainGeometryFS_hodgeForm_herm hG x
    (PeriodDomainGeometryAst_realLift X x))
  change (d1b_hodgeForm n Q G (PeriodDomainGeometryAst_realLift X x) x).re =
    (d1b_hodgeForm n Q G x (PeriodDomainGeometryAst_realLift X x)).re at hh
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, LinearMap.sub_apply,
    Complex.sub_re]
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.zero_re] at hr
  change (Q.baseChange ℂ (PeriodDomainGeometryAst_realLift X (d1b_weil n G x)) (sigmaQ V x)).re +
    (d1b_hodgeForm n Q G x (PeriodDomainGeometryAst_realLift X x)).re = 0 at hr
  change _ - (d1b_hodgeForm n Q G (PeriodDomainGeometryAst_realLift X x) x).re = _
  linarith

theorem PeriodDomainGeometryFS_weilE_deriv {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {γ : ℝ → d1b_Flag V} (hγ : d1b_IsAdmissible n Q f γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a c : ℤ) :
    HasDerivWithinAt (fun s ↦ PeriodDomainGeometryGeo_weilE n Q a c (γ s))
      (PeriodDomainGeometryGeo_theta V
          (PeriodDomainGeometryAst_realLift (PeriodDomainGeometryAst_velocity Q γ t)) *
        PeriodDomainGeometryGeo_weilE n Q a c (γ t) -
        PeriodDomainGeometryGeo_weilE n Q a c (γ t) * PeriodDomainGeometryGeo_theta V
          (PeriodDomainGeometryAst_realLift (PeriodDomainGeometryAst_velocity Q γ t)))
      (Icc 0 1) t := by
  classical
  let A := PeriodDomainGeometryGeo_theta V
    (PeriodDomainGeometryAst_realLift (PeriodDomainGeometryAst_velocity Q γ t))
  let P := fun p ↦ PeriodDomainGeometryGeo_obl Q (γ t) p
  have hd : HasDerivWithinAt (fun s ↦ PeriodDomainGeometryGeo_weilE n Q a c (γ s))
      (∑ p ∈ Finset.Icc a c, Iexp (2 * p - n) •
        ((A * P p - P p * A) - (A * P (p + 1) - P (p + 1) * A))) (Icc 0 1) t :=
    HasDerivWithinAt.fun_sum fun p _ ↦ by
      simpa only [A, P, Pi.smul_apply, Pi.sub_apply] using
        HasDerivWithinAt.fun_const_smul (Iexp (2 * p - n))
          ((PeriodDomainGeometryFS_obl_deriv hγ ht p).fun_sub
            (PeriodDomainGeometryFS_obl_deriv hγ ht (p + 1)))
  convert hd using 1
  change A * (∑ p ∈ Finset.Icc a c, Iexp (2 * p - n) • (P p - P (p + 1))) -
    (∑ p ∈ Finset.Icc a c, Iexp (2 * p - n) • (P p - P (p + 1))) * A = _
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_sub_distrib, ← smul_sub]
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  noncomm_ring

/-- The first variation of the Hodge norm in the chart centred at the evaluation point.
Source: Schmid, Invent. Math. 22 (1973), Lemma 4.5. -/
theorem PeriodDomainGeometryAst_hodgeNormSq_deriv {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {γ : ℝ → d1b_Flag V} (hγ : d1b_IsAdmissible n Q f γ)
    (x : ℂ ⊗[ℚ] V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ d1b_hodgeNormSq n Q (γ s) x)
      (-2 * (d1b_hodgeForm n Q (γ t)
        (PeriodDomainGeometryAst_realLift (PeriodDomainGeometryAst_velocity Q γ t) x) x).re)
      (Icc 0 1) t := by
  classical
  let e := d1b_euclid V
  let θ := PeriodDomainGeometryGeo_theta V
  let X := PeriodDomainGeometryAst_velocity Q γ t
  let A := PeriodDomainGeometryAst_realLift X
  have hG₀ := PeriodDomainGeometryGeo_mem_compactDual (hγ.1 t ht)
  obtain ⟨a, ha⟩ := hG₀.1.exhaustive
  obtain ⟨c, hc⟩ := hG₀.1.separated
  let W := fun s ↦ PeriodDomainGeometryGeo_weilE n Q a c (γ s)
  have hW (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : W s = θ (d1b_weil n (γ s)) := by
    have hG := PeriodDomainGeometryGeo_mem_compactDual (hγ.1 s hs)
    have ha' := PeriodDomainGeometryGeo_eq_top_of_le hG₀ hG ha le_rfl
    have hc' := PeriodDomainGeometryGeo_eq_bot_of_le hG₀ hG hc le_rfl
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨z, rfl⟩ := e.surjective v
    rw [PeriodDomainGeometryGeo_theta_apply, show d1b_euclid V = e from rfl,
      LinearEquiv.symm_apply_apply]
    exact PeriodDomainGeometryGeo_weilE_eq (hγ.1 s hs) hG ha' hc'
      (fun p _ ↦ PeriodDomainGeometryGeo_isUnit_hodgeOp (hγ.1 s hs) p) z
  let l : (FSE →L[ℂ] FSE) →L[ℝ] ℝ :=
    (Complex.reCLM.comp ((PeriodDomainGeometryGeo_hermFun Q (e x)).restrictScalars ℝ)).comp
      ((ContinuousLinearMap.apply ℂ FSE (e x)).restrictScalars ℝ)
  have hd := l.hasFDerivAt.comp_hasDerivWithinAt t
    (PeriodDomainGeometryFS_weilE_deriv hγ ht a c)
  have he : (fun s ↦ d1b_hodgeNormSq n Q (γ s) x) =ᶠ[𝓝[Icc 0 1] t]
      (fun s ↦ l (W s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hW s hs]
    change _ = (Q.baseChange ℂ (e.symm (θ (d1b_weil n (γ s)) (e x)))
      (sigmaQ V (e.symm (e x)))).re
    rw [PeriodDomainGeometryGeo_theta_apply, show d1b_euclid V = e from rfl,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  have hd' := hd.congr_of_eventuallyEq he (he.self_of_nhdsWithin ht)
  convert hd' using 1
  change -2 * (d1b_hodgeForm n Q (γ t) (A x) x).re = l (θ A * W t - W t * θ A)
  rw [hW t ht, ← map_mul, ← map_mul, ← map_sub]
  change -2 * (d1b_hodgeForm n Q (γ t) (A x) x).re =
    (Q.baseChange ℂ (e.symm (θ (A * d1b_weil n (γ t) - d1b_weil n (γ t) * A) (e x)))
      (sigmaQ V (e.symm (e x)))).re
  rw [PeriodDomainGeometryGeo_theta_apply, show d1b_euclid V = e from rfl,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact (PeriodDomainGeometryFS_variation_pairing (hγ.1 t ht)
    (PeriodDomainGeometryAst_velocity_mem hγ ht).1 x).symm

/-- A uniform algebraic estimate for the first variation on the lower Hodge space.
Source: Schmid, Invent. Math. 22 (1973), Lemma 4.5. -/
theorem PeriodDomainGeometryAst_realLift_bound (n : ℤ) (Q : LinearMap.BilinForm ℚ V)
    (f : ℤ → ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (G : d1b_Flag V),
      G ∈ d1_PeriodDomain n Q f → ∀ X ∈ d1b_nil Q (d1b_conj G), ∀ x : ℂ ⊗[ℚ] V,
        |-2 * (d1b_hodgeForm n Q G (PeriodDomainGeometryAst_realLift X x) x).re| ≤
          C * Real.sqrt (d1b_gsNormSq n Q G X) * d1b_hodgeNormSq n Q G x := by
  refine ⟨4, by norm_num, ?_⟩
  intro G hG X hX x
  have h₁ := PeriodDomainGeometryFS_hodgeForm_apply_bound hG X x
  have h₂ := PeriodDomainGeometryFS_hodgeForm_apply_bound hG X (sigmaQ V x)
  have hK : d1b_hodgeNormSq n Q G (sigmaQ V x) = d1b_hodgeNormSq n Q G x := by
    unfold d1b_hodgeNormSq
    rw [PeriodDomainGeometryFS_hodgeForm_sigma hG]
    rfl
  have hconj : d1b_hodgeForm n Q G (PeriodDomainGeometryGeo_conjMap X x) x =
      star (d1b_hodgeForm n Q G (X (sigmaQ V x)) (sigmaQ V x)) := by
    rw [← PeriodDomainGeometryFS_hodgeForm_sigma hG, sigmaQ_involutive]
    rfl
  rw [hK] at h₂
  have ha := (Complex.abs_re_le_norm (d1b_hodgeForm n Q G (X x) x)).trans h₁
  have hb := (Complex.abs_re_le_norm
    (d1b_hodgeForm n Q G (PeriodDomainGeometryGeo_conjMap X x) x)).trans
    (by simpa only [hconj, norm_star] using h₂)
  have hadd : (d1b_hodgeForm n Q G (PeriodDomainGeometryAst_realLift X x) x).re =
      (d1b_hodgeForm n Q G (X x) x).re +
        (d1b_hodgeForm n Q G (PeriodDomainGeometryGeo_conjMap X x) x).re := by
    simp only [PeriodDomainGeometryAst_realLift, LinearMap.add_apply, d1b_hodgeForm,
      map_add, LinearMap.add_apply, Complex.add_re]
  rw [hadd, abs_mul]
  norm_num only [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  have hab := abs_add_le
    (d1b_hodgeForm n Q G (X x) x).re
    (d1b_hodgeForm n Q G (PeriodDomainGeometryGeo_conjMap X x) x).re
  nlinarith

end HodgeLean.Foundations.Program
