module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoSmooth
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoTransitive
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

noncomputable section
open Module Set Topology Laplacian
open scoped TensorProduct Matrix ComplexOrder Matrix.Norms.Frobenius
namespace HodgeLean.Foundations.Program
open HodgeBlocks
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- The adjoint in the Hodge form, in the fixed matrix coordinates.
Source: Horn--Johnson, Matrix Analysis, §7.2. -/
def PeriodDomainGeometryAst_hodgeAdjoint (n : ℤ) (Q : LinearMap.BilinForm ℚ V)
    (G : d1b_Flag V) (X : Module.End ℂ (ℂ ⊗[ℚ] V)) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  (LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)).symm
    ((d1b_gram n Q G)ᵀ⁻¹ *
      (LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _) X)ᴴ * (d1b_gram n Q G)ᵀ)

/-- The commutator of a tangent endomorphism with its Hodge adjoint.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9. -/
def PeriodDomainGeometryAst_commutator (n : ℤ) (Q : LinearMap.BilinForm ℚ V)
    (G : d1b_Flag V) (X : Module.End ℂ (ℂ ⊗[ℚ] V)) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  X * PeriodDomainGeometryAst_hodgeAdjoint n Q G X -
    PeriodDomainGeometryAst_hodgeAdjoint n Q G X * X

/-- Horizontal endomorphisms raise the finite conjugate filtration. -/
theorem PeriodDomainGeometryFA_horizontal_nilpotent
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) : IsNilpotent X := by
  exact PeriodDomainGeometryGeo_isNilpotent_of_raises (d1b_conj G)
    (PeriodDomainGeometryGeo_conj_mem hG).1.1 X hX.1.2

/-- A nilpotent normal complex matrix vanishes by positivity of the trace pairing. -/
theorem PeriodDomainGeometryFA_nilpotent_normal_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hnil : IsNilpotent A) (hnormal : A * Aᴴ = Aᴴ * A) : A = 0 := by
  have hc : Commute Aᴴ A := hnormal.symm
  have ht := Matrix.isNilpotent_trace_of_isNilpotent (hc.isNilpotent_mul_left hnil)
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (isNilpotent_iff_eq_zero.mp ht)

/-- The Hodge form is conjugate symmetric on the whole vector space. -/
theorem PeriodDomainGeometryFA_hodgeForm_hermitian
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (x y : ℂ ⊗[ℚ] V) :
    d1b_hodgeForm n Q G y x = star (d1b_hodgeForm n Q G x y) := by
  classical
  have htop := (d1_hodgePiece_isInternal hG.1.hodge).submodule_iSup_eq_top
  have hm (v : ℂ ⊗[ℚ] V) : v ∈ ⨆ i, d1_hodgePiece n G i := by
    rw [htop]; trivial
  have hadd (u v w : ℂ ⊗[ℚ] V) :
      d1b_hodgeForm n Q G (u + v) w =
        d1b_hodgeForm n Q G u w + d1b_hodgeForm n Q G v w := by
    simp only [d1b_hodgeForm, map_add, LinearMap.add_apply]
  have hadd' (u v w : ℂ ⊗[ℚ] V) :
      d1b_hodgeForm n Q G u (v + w) =
        d1b_hodgeForm n Q G u v + d1b_hodgeForm n Q G u w := by
    simp only [d1b_hodgeForm, map_add]
  have hz (v : ℂ ⊗[ℚ] V) : d1b_hodgeForm n Q G 0 v = 0 ∧
      d1b_hodgeForm n Q G v 0 = 0 := by simp [d1b_hodgeForm]
  refine Submodule.iSup_induction (d1_hodgePiece n G)
    (motive := fun x ↦ d1b_hodgeForm n Q G y x = star (d1b_hodgeForm n Q G x y))
    (hm x) ?_ (by simp [hz]) (fun a b ha hb ↦ by simp only [hadd, hadd', ha, hb, star_add])
  rintro ⟨p, q⟩ x hx
  by_cases hpq : p + q = n
  swap
  · have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp
      (d1_hodgePiece_supported n G (p, q) hpq ▸ hx)
    simp [hx0, hz]
  have hq : q = n - p := by omega
  subst q
  refine Submodule.iSup_induction (d1_hodgePiece n G)
    (motive := fun y ↦ d1b_hodgeForm n Q G y x = star (d1b_hodgeForm n Q G x y))
    (hm y) ?_ (by simp [hz]) (fun a b ha hb ↦ by simp only [hadd, hadd', ha, hb, star_add])
  rintro ⟨r, s⟩ y hy
  by_cases hrs : r + s = n
  swap
  · have hy0 : y = 0 := (Submodule.mem_bot ℂ).mp
      (d1_hodgePiece_supported n G (r, s) hrs ▸ hy)
    simp [hy0, hz]
  have hs : s = n - r := by omega
  subst s
  by_cases hpr : p = r
  · subst r
    simp only [d1b_hodgeForm,
      PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hG p hx,
      PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hG p hy,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact PeriodDomainGeometryGeo_hform_herm hG.1.symm p x y
  · rw [PeriodDomainGeometryGeo_hodgeForm_eq_zero_of_mem_ne n Q f hG hpr hx hy,
      PeriodDomainGeometryGeo_hodgeForm_eq_zero_of_mem_ne n Q f hG (Ne.symm hpr) hy hx,
      star_zero]

/-- Positivity of the Hodge form gives a positive definite Gram matrix. -/
theorem PeriodDomainGeometryFA_gram_posDef
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    (d1b_gram n Q G).PosDef := by
  classical
  have hh : (d1b_gram n Q G).IsHermitian := by
    ext i j
    exact (PeriodDomainGeometryFA_hodgeForm_hermitian hG
      (Module.finBasis ℂ _ j) (Module.finBasis ℂ _ i)).symm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hh ?_
  intro v hv
  let b := Module.finBasis ℂ (ℂ ⊗[ℚ] V)
  let x := ∑ i, star (v i) • b i
  have hx : x ≠ 0 := by
    intro hx
    apply hv
    ext i
    have hi := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ star (v i)) hx i
    simpa using hi
  have he : d1b_hodgeForm n Q G x x = star v ⬝ᵥ ((d1b_gram n Q G) *ᵥ v) := by
    simp only [x, d1b_hodgeForm, map_sum, map_smul, map_smulₛₗ, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, d1b_gram, Matrix.of_apply,
      Finset.mul_sum, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
    ring
  rw [← he, RCLike.pos_iff]
  refine ⟨PeriodDomainGeometryGeo_hodgeNormSq_pos n Q f hG hx, ?_⟩
  exact Complex.conj_eq_iff_im.mp (PeriodDomainGeometryFA_hodgeForm_hermitian hG x x).symm

open scoped MatrixOrder in
/-- A positive definite complex matrix is the Gram matrix of an invertible matrix. -/
theorem PeriodDomainGeometryFA_posDef_factor
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℂ}
    (hN : N.PosDef) : ∃ S : Matrix ι ι ℂ, IsUnit S ∧ N = Sᴴ * S := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.posSemidef.nonneg
  refine ⟨S, ?_, hS⟩
  apply (Matrix.isUnit_iff_isUnit_det S).mpr
  have hd := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  rw [hS, Matrix.det_mul] at hd
  exact (IsUnit.mul_iff.mp hd).2

/-- The standard matrix trace pairing is positive away from zero. -/
theorem PeriodDomainGeometryFA_trace_norm_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A ≠ 0) :
    0 < (Matrix.trace (Aᴴ * A)).re := by
  have hn := (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
  have hz : Matrix.trace (Aᴴ * A) ≠ 0 := fun h ↦
    hA (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  exact (RCLike.pos_iff.mp (lt_of_le_of_ne hn (Ne.symm hz))).1

/-- Compactness gives a uniform commutator bound on normalized matrices of bounded nilpotence. -/
theorem PeriodDomainGeometryFA_nilpotent_unit_bound
    (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Matrix ι ι ℂ, A ^ k = 0 → ‖A‖ = 1 →
      c * (Matrix.trace (Aᴴ * A)).re ^ 2 ≤
        (Matrix.trace ((A * Aᴴ - Aᴴ * A)ᴴ * (A * Aᴴ - Aᴴ * A))).re := by
  let H : Matrix ι ι ℂ → ℝ := fun A ↦ (Matrix.trace (Aᴴ * A)).re
  let B : Matrix ι ι ℂ → Matrix ι ι ℂ := fun A ↦ A * Aᴴ - Aᴴ * A
  let F : Matrix ι ι ℂ → ℝ := fun A ↦ H (B A) / (H A) ^ 2
  let S : Set (Matrix ι ι ℂ) := Metric.sphere 0 1 ∩ {A | A ^ k = 0}
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_right
    (isClosed_eq (continuous_id.pow k) continuous_const)
  have hne {A : Matrix ι ι ℂ} (hA : A ∈ S) : A ≠ 0 := by
    intro h
    have hnorm : ‖A‖ = 1 := mem_sphere_zero_iff_norm.mp hA.1
    simpa [h] using hnorm
  have hH : Continuous H := by
    simp only [H, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  have hB : Continuous B := by
    simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply]
    fun_prop
  have hF : ContinuousOn F S := by
    intro A hA
    exact ((hH.comp hB).continuousAt.div (hH.continuousAt.pow 2)
      (pow_ne_zero _ (ne_of_gt (PeriodDomainGeometryFA_trace_norm_pos (hne hA))))).continuousWithinAt
  have hpos {A : Matrix ι ι ℂ} (hA : A ∈ S) : 0 < F A := by
    apply div_pos
    · apply PeriodDomainGeometryFA_trace_norm_pos
      intro h
      exact hne hA (PeriodDomainGeometryFA_nilpotent_normal_eq_zero ⟨k, hA.2⟩
        (sub_eq_zero.mp h))
    · exact sq_pos_of_pos (PeriodDomainGeometryFA_trace_norm_pos (hne hA))
  by_cases hs : S.Nonempty
  · obtain ⟨A₀, hA₀, hmin⟩ := hS.exists_isMinOn hs hF
    refine ⟨F A₀, hpos hA₀, fun A hk hnorm ↦ ?_⟩
    have hA : A ∈ S := ⟨mem_sphere_zero_iff_norm.mpr hnorm, hk⟩
    exact (le_div_iff₀ (sq_pos_of_pos (PeriodDomainGeometryFA_trace_norm_pos (hne hA)))).mp
      (hmin hA)
  · exact ⟨1, one_pos, fun A hk hnorm ↦
      (hs ⟨A, mem_sphere_zero_iff_norm.mpr hnorm, hk⟩).elim⟩

/-- Real rescaling of the standard matrix trace norm. -/
theorem PeriodDomainGeometryFA_trace_norm_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (A : Matrix ι ι ℂ) :
    (Matrix.trace (((r : ℂ) • A)ᴴ * ((r : ℂ) • A))).re =
      r ^ 2 * (Matrix.trace (Aᴴ * A)).re := by
  simp only [Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_smul, smul_eq_mul]
  rw [show (r : ℂ) * r = ((r ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul]

/-- Homogeneity extends the compact normalized estimate to every matrix with a fixed nilpotence exponent. -/
theorem PeriodDomainGeometryFA_nilpotent_matrix_bound
    (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Matrix ι ι ℂ, A ^ k = 0 →
      c * (Matrix.trace (Aᴴ * A)).re ^ 2 ≤
        (Matrix.trace ((A * Aᴴ - Aᴴ * A)ᴴ * (A * Aᴴ - Aᴴ * A))).re := by
  obtain ⟨c, hc, hb⟩ := PeriodDomainGeometryFA_nilpotent_unit_bound ι k
  refine ⟨c, hc, fun A hk ↦ ?_⟩
  by_cases hA : A = 0
  · simp [hA]
  have hn : 0 < ‖A‖ := norm_pos_iff.mpr hA
  let r : ℝ := ‖A‖⁻¹
  have hr : 0 < r := inv_pos.mpr hn
  have hk' : (((r : ℂ) • A) ^ k) = 0 := by rw [smul_pow, hk, smul_zero]
  have hnorm : ‖(r : ℂ) • A‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact inv_mul_cancel₀ hn.ne'
  have he : ((r : ℂ) • A) * ((r : ℂ) • A)ᴴ -
      ((r : ℂ) • A)ᴴ * ((r : ℂ) • A) =
        ((r ^ 2 : ℝ) : ℂ) • (A * Aᴴ - Aᴴ * A) := by
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub]
    congr 1
    push_cast
    ring
  have h := hb ((r : ℂ) • A) hk' hnorm
  rw [he, PeriodDomainGeometryFA_trace_norm_smul,
    PeriodDomainGeometryFA_trace_norm_smul] at h
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (sq_pos_of_pos hr))).mp
  convert h using 1 <;> ring

/-- Conjugating by a Gram factor carries the metric adjoint to conjugate transpose. -/
theorem PeriodDomainGeometryFA_adjoint_normalize
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S A : Matrix ι ι ℂ) (hS : IsUnit S) :
    S * ((Sᴴ * S)⁻¹ * Aᴴ * (Sᴴ * S)) * S⁻¹ = (S * A * S⁻¹)ᴴ := by
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hS
  simp only [Matrix.mul_inv_rev, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hd, one_mul,
    Matrix.mul_nonsing_inv_cancel_right S _ hd]

/-- A Gram factor identifies the metric trace norm with the standard trace norm. -/
theorem PeriodDomainGeometryFA_trace_norm_normalize
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S A : Matrix ι ι ℂ) (hS : IsUnit S) :
    Matrix.trace ((Sᴴ * S)⁻¹ * Aᴴ * (Sᴴ * S) * A) =
      Matrix.trace ((S * A * S⁻¹)ᴴ * (S * A * S⁻¹)) := by
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hS
  rw [← PeriodDomainGeometryFA_adjoint_normalize S A hS]
  have he (J : Matrix ι ι ℂ) :
      (S * J * S⁻¹) * (S * A * S⁻¹) = S * (J * A) * S⁻¹ := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left S _ hd]
  rw [he, Matrix.trace_mul_cycle S _ S⁻¹, Matrix.nonsing_inv_mul S hd, one_mul]

/-- The nilpotent commutator constant is independent of the positive definite metric. -/
theorem PeriodDomainGeometryFA_metric_matrix_bound
    (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : Matrix ι ι ℂ, N.PosDef →
      ∀ A : Matrix ι ι ℂ, A ^ k = 0 →
        let J := N⁻¹ * Aᴴ * N
        let B := A * J - J * A
        c * (Matrix.trace (J * A)).re ^ 2 ≤
          (Matrix.trace (N⁻¹ * Bᴴ * N * B)).re := by
  obtain ⟨c, hc, hb⟩ := PeriodDomainGeometryFA_nilpotent_matrix_bound ι k
  refine ⟨c, hc, fun N hN A hk ↦ ?_⟩
  obtain ⟨S, hS, rfl⟩ := PeriodDomainGeometryFA_posDef_factor hN
  dsimp only
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hmul (A B : Matrix ι ι ℂ) :
      (S * A * S⁻¹) * (S * B * S⁻¹) = S * (A * B) * S⁻¹ := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left S _ hd]
  have hp (j : ℕ) : (S * A * S⁻¹) ^ j = S * A ^ j * S⁻¹ := by
    induction j with
    | zero => simp only [pow_zero, mul_one, Matrix.mul_nonsing_inv S hd]
    | succ j ih => rw [pow_succ, ih, hmul, ← pow_succ]
  have hcomm :
      S * (A * ((Sᴴ * S)⁻¹ * Aᴴ * (Sᴴ * S)) -
        ((Sᴴ * S)⁻¹ * Aᴴ * (Sᴴ * S)) * A) * S⁻¹ =
      (S * A * S⁻¹) * (S * A * S⁻¹)ᴴ -
        (S * A * S⁻¹)ᴴ * (S * A * S⁻¹) := by
    rw [mul_sub, sub_mul,
      ← hmul A ((Sᴴ * S)⁻¹ * Aᴴ * (Sᴴ * S)),
      ← hmul ((Sᴴ * S)⁻¹ * Aᴴ * (Sᴴ * S)) A,
      PeriodDomainGeometryFA_adjoint_normalize S A hS]
  rw [PeriodDomainGeometryFA_trace_norm_normalize S A hS,
    PeriodDomainGeometryFA_trace_norm_normalize S _ hS, hcomm]
  exact hb (S * A * S⁻¹) (by rw [hp, hk, mul_zero, zero_mul])

/-- The algebraic commutator estimate on horizontal endomorphisms.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9. -/
theorem PeriodDomainGeometryAst_uniform_commutator
    (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ G ∈ d1_PeriodDomain n Q f,
      ∀ X ∈ d1b_horizontal Q G (d1b_conj G),
        c * (d1b_gsNormSq n Q G X) ^ 2 ≤
          d1b_gsNormSq n Q G (PeriodDomainGeometryAst_commutator n Q G X) := by
  classical
  let b := Module.finBasis ℂ (ℂ ⊗[ℚ] V)
  let e := LinearMap.toMatrixAlgEquiv b
  obtain ⟨c, hc, hb⟩ := PeriodDomainGeometryFA_metric_matrix_bound
    (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) (finrank ℂ (ℂ ⊗[ℚ] V))
  refine ⟨c, hc, fun G hG X hX ↦ ?_⟩
  have hp : X ^ finrank ℂ (ℂ ⊗[ℚ] V) = 0 :=
    LimitMixedHodgeTop2.nilpotent_pow_finrank_eq_zero
      (PeriodDomainGeometryFA_horizontal_nilpotent hG hX)
  have hp' : (e X) ^ finrank ℂ (ℂ ⊗[ℚ] V) = 0 := by
    rw [← map_pow, hp, map_zero]
  let N := (d1b_gram n Q G)ᵀ
  have hN : N.PosDef := (PeriodDomainGeometryFA_gram_posDef hG).transpose
  have he : e (PeriodDomainGeometryAst_hodgeAdjoint n Q G X) = N⁻¹ * (e X)ᴴ * N := by
    exact (LinearMap.toMatrix b b).apply_symm_apply _
  have hcomm : e (PeriodDomainGeometryAst_commutator n Q G X) =
      (e X) * (N⁻¹ * (e X)ᴴ * N) - (N⁻¹ * (e X)ᴴ * N) * (e X) := by
    simp only [PeriodDomainGeometryAst_commutator, map_sub, map_mul, he]
  change c * (Matrix.trace (N⁻¹ * (e X)ᴴ * N * (e X))).re ^ 2 ≤
    (Matrix.trace (N⁻¹ * (e (PeriodDomainGeometryAst_commutator n Q G X))ᴴ * N *
      (e (PeriodDomainGeometryAst_commutator n Q G X)))).re
  rw [hcomm]
  exact hb N hN (e X) hp'

/-- Evaluating a continuous linear derivative commutes with differentiating once more. -/
theorem PeriodDomainGeometryFA_derivative_eval
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (z v w : E) (hg : ContDiffAt ℝ 2 g z) :
    fderiv ℝ (fun x ↦ fderiv ℝ g x v) z w = fderiv ℝ (fderiv ℝ g) z w v := by
  rw [fderiv_clm_apply ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]

/-- The real Hessian of a logarithm separates the Hessian and first derivative terms. -/
theorem PeriodDomainGeometryFA_hessian_log
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (z v w : E) (hg : ContDiffAt ℝ 2 g z) (hg0 : g z ≠ 0) :
    fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (g x))) z w v =
      (g z)⁻¹ * fderiv ℝ (fderiv ℝ g) z w v -
        (g z ^ 2)⁻¹ * (fderiv ℝ g z w) * (fderiv ℝ g z v) := by
  have he : (fun x ↦ fderiv ℝ (fun y ↦ Real.log (g y)) x v) =ᶠ[𝓝 z]
      (fun x ↦ (g x)⁻¹ * fderiv ℝ g x v) := by
    filter_upwards [hg.eventually (by norm_num), hg.continuousAt.eventually_ne hg0] with x hx hx0
    rw [fderiv.log (hx.differentiableAt (by norm_num)) hx0]
    rfl
  rw [← PeriodDomainGeometryFA_derivative_eval _ z v w (hg.log hg0), he.fderiv_eq]
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hi := (hasDerivAt_inv hg0).comp_hasFDerivAt z
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hm := (hi.mul (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z))).fderiv
  simp only [Pi.mul_def, Function.comp_def] at hm
  rw [hm]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  ring

/-- The Laplacian of the logarithm of a nonzero real function on the complex plane. -/
theorem PeriodDomainGeometryFA_laplacian_log
    (g : ℂ → ℝ) {z : ℂ} (hg : ContDiffAt ℝ 2 g z) (hg0 : g z ≠ 0) :
    Δ (fun w ↦ Real.log (g w)) z = Δ g z / g z -
      ((fderiv ℝ g z 1) ^ 2 + (fderiv ℝ g z Complex.I) ^ 2) / (g z) ^ 2 := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [PeriodDomainGeometryFA_hessian_log g z 1 1 hg hg0,
    PeriodDomainGeometryFA_hessian_log g z Complex.I Complex.I hg hg0]
  ring

/-- Express the local logarithmic speed bound as an inequality for the speed Hessian. -/
theorem PeriodDomainGeometryFA_log_speed_iff
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U)
    (hpos : 0 < d1b_speedSq n Q Φ z) :
    (d1b_gsNormSq n Q (Φ z)
        (PeriodDomainGeometryAst_commutator n Q (Φ z) (d1b_tangent Q Φ z)) /
      d1b_speedSq n Q Φ z ≤ Δ (fun w ↦ Real.log (d1b_speedSq n Q Φ w)) z) ↔
    d1b_gsNormSq n Q (Φ z)
        (PeriodDomainGeometryAst_commutator n Q (Φ z) (d1b_tangent Q Φ z)) *
      d1b_speedSq n Q Φ z +
        ((fderiv ℝ (d1b_speedSq n Q Φ) z 1) ^ 2 +
          (fderiv ℝ (d1b_speedSq n Q Φ) z Complex.I) ^ 2) ≤
      d1b_speedSq n Q Φ z * Δ (d1b_speedSq n Q Φ) z := by
  have hs := (PeriodDomainGeometryGeo_speedSq_contDiffOn Φ hU hhol hD z hz).contDiffAt
    (hU.mem_nhds hz)
  rw [PeriodDomainGeometryFA_laplacian_log _ hs hpos.ne']
  rw [le_sub_iff_add_le, ← mul_le_mul_iff_left₀ (sq_pos_of_pos hpos)]
  field_simp

/-- A horizontal chart endomorphism lowers the first Hodge index by exactly one. -/
theorem PeriodDomainGeometryFA_horizontal_piece
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {G : d1b_Flag V}
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) (p : ℤ)
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ d1_hodgePiece n G (p, n - p)) :
    X x ∈ d1_hodgePiece n G (p - 1, n - (p - 1)) := by
  change ℤ → Submodule ℂ (ℂ ⊗[ℚ] V) at G
  rw [d1hs_hodgePiece_of_eq (show p + (n - p) = n by omega)] at hx
  rw [d1hs_hodgePiece_of_eq (show (p - 1) + (n - (p - 1)) = n by omega)]
  refine ⟨hX.2 p x hx.1, ?_⟩
  have h := hX.1.2 (n - p) x hx.2
  change X x ∈ (G (n - (p - 1))).map (sigmaQ V)
  rw [show n - (p - 1) = n - p + 1 by omega]
  exact h

/-- The Weil operator anticommutes with horizontal endomorphisms. -/
theorem PeriodDomainGeometryFA_weil_horizontal
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) (x : ℂ ⊗[ℚ] V) :
    d1b_weil n G (X x) = -X (d1b_weil n G x) := by
  classical
  have hx : x ∈ ⨆ i, d1_hodgePiece n G i := by
    rw [(d1_hodgePiece_isInternal hG.1.hodge).submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction (d1_hodgePiece n G)
    (motive := fun x ↦ d1b_weil n G (X x) = -X (d1b_weil n G x))
    hx ?_ (by simp) (fun a b ha hb ↦ by simp only [map_add, ha, hb, neg_add])
  rintro ⟨p, q⟩ y hy
  by_cases hpq : p + q = n
  swap
  · have hy0 : y = 0 := (Submodule.mem_bot ℂ).mp
      (d1_hodgePiece_supported n G (p, q) hpq ▸ hy)
    simp [hy0]
  have hq : q = n - p := by omega
  subst q
  rw [PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hG (p - 1)
      (PeriodDomainGeometryFA_horizontal_piece hX p hy),
    PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hG p hy, map_smul]
  have hi : Iexp (2 * (p - 1) - n) = -Iexp (2 * p - n) := by
    unfold Iexp
    rw [show 2 * (p - 1) - n = (2 * p - n) + (-2) by omega,
      zpow_add₀ Complex.I_ne_zero]
    norm_num
  rw [hi, neg_smul]

/-- Conjugation gives the adjoint pairing for a horizontal endomorphism. -/
theorem PeriodDomainGeometryFA_horizontal_pairing
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) (x y : ℂ ⊗[ℚ] V) :
    d1b_hodgeForm n Q G (X x) y =
      d1b_hodgeForm n Q G x (PeriodDomainGeometryGeo_conjMap X y) := by
  have hσ : sigmaQ V (PeriodDomainGeometryGeo_conjMap X y) = X (sigmaQ V y) := by
    rw [PeriodDomainGeometryGeo_conjMap_apply, sigmaQ_involutive]
  simp only [d1b_hodgeForm, PeriodDomainGeometryFA_weil_horizontal hG hX,
    hσ, map_neg, LinearMap.neg_apply]
  have h := hX.1.1 (d1b_weil n G x) (sigmaQ V y)
  linear_combination -h

/-- The Hodge adjoint of a horizontal endomorphism is its real conjugate. -/
theorem PeriodDomainGeometryFA_horizontal_adjoint
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) :
    PeriodDomainGeometryAst_hodgeAdjoint n Q G X = PeriodDomainGeometryGeo_conjMap X := by
  classical
  let b := Module.finBasis ℂ (ℂ ⊗[ℚ] V)
  let e := LinearMap.toMatrix b b
  let A := e X
  let B := e (PeriodDomainGeometryGeo_conjMap X)
  let N := (d1b_gram n Q G)ᵀ
  have hN : Nᴴ = N := (PeriodDomainGeometryFA_gram_posDef hG).transpose.isHermitian
  have hmat : N * A = Bᴴ * N := by
    ext j i
    have h := PeriodDomainGeometryFA_horizontal_pairing hG hX (b i) (b j)
    rw [← b.sum_repr (X (b i)), ← b.sum_repr (PeriodDomainGeometryGeo_conjMap X (b j))] at h
    simp only [d1b_hodgeForm, map_sum, map_smul, map_smulₛₗ,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
    simp only [N, A, B, e, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, d1b_gram, Matrix.of_apply]
    change (∑ k, d1b_hodgeForm n Q G (b k) (b j) * b.repr (X (b i)) k) =
      ∑ k, star (b.repr (PeriodDomainGeometryGeo_conjMap X (b j)) k) *
        d1b_hodgeForm n Q G (b i) (b k)
    simp only [d1b_hodgeForm]
    convert h using 1
    · apply Finset.sum_congr rfl
      intro k _
      ring
    · simp only [starRingEnd_apply]
  have ht := congrArg Matrix.conjTranspose hmat
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hN] at ht
  have hd : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp
    (PeriodDomainGeometryFA_gram_posDef hG).transpose.isUnit
  apply e.injective
  change e (e.symm (N⁻¹ * Aᴴ * N)) = B
  rw [e.apply_symm_apply, Matrix.mul_assoc, ht, Matrix.nonsing_inv_mul_cancel_left N B hd]

/-- On horizontal vectors the metric trace norm uses real conjugation alone. -/
theorem PeriodDomainGeometryFA_horizontal_norm_trace
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_horizontal Q G (d1b_conj G)) :
    d1b_gsNormSq n Q G X =
      (Matrix.trace (LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)
        (PeriodDomainGeometryGeo_conjMap X) *
          LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _) X)).re := by
  let e := LinearMap.toMatrix (Module.finBasis ℂ (ℂ ⊗[ℚ] V))
    (Module.finBasis ℂ (ℂ ⊗[ℚ] V))
  have h := congrArg e (PeriodDomainGeometryFA_horizontal_adjoint hG hX)
  change e (e.symm ((d1b_gram n Q G)ᵀ⁻¹ * (e X)ᴴ * (d1b_gram n Q G)ᵀ)) =
    e (PeriodDomainGeometryGeo_conjMap X) at h
  rw [e.apply_symm_apply] at h
  change (Matrix.trace ((d1b_gram n Q G)ᵀ⁻¹ * (e X)ᴴ * (d1b_gram n Q G)ᵀ * e X)).re = _
  rw [h]

/-- The real product rule for composition of complex linear operators. -/
theorem PeriodDomainGeometryFA_hasDerivAt_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {A : ℝ → F →L[ℂ] G} {B : ℝ → E →L[ℂ] F}
    {A' : F →L[ℂ] G} {B' : E →L[ℂ] F} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ (A s).comp (B s))
      (A'.comp (B t) + (A t).comp B') t := by
  let C := (ContinuousLinearMap.compL ℂ E F G).bilinearRestrictScalars ℝ
  have h := (C.isBoundedBilinearMap.hasFDerivAt (A t, B t)).comp_hasDerivAt t
    (hA.prodMk hB)
  simpa only [IsBoundedBilinearMap.deriv_apply, C, Function.comp_def,
    ContinuousLinearMap.bilinearRestrictScalars_apply_apply,
    ContinuousLinearMap.compL_apply, add_comm] using h

/-- Differentiate a frame projection when both its range and its kernel vary. -/
theorem PeriodDomainGeometryFA_hasDerivAt_moving_frameProj
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {A : ℝ → F →L[ℂ] E} {B : ℝ → E →L[ℂ] F}
    {A' : F →L[ℂ] E} {B' : E →L[ℂ] F} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t)
    (hBA : (B t).comp (A t) = 1) :
    HasDerivAt
      (fun s ↦ (A s).comp ((Ring.inverse ((B s).comp (A s))).comp (B s)))
      (((1 - (A t).comp (B t)).comp (A'.comp (B t))) +
        (A t).comp (B'.comp (1 - (A t).comp (B t)))) t := by
  have hM := PeriodDomainGeometryFA_hasDerivAt_comp hB hA
  have hI : HasDerivAt (fun s ↦ Ring.inverse ((B s).comp (A s)))
      (-(B'.comp (A t) + (B t).comp A')) t := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (F →L[ℂ] F)ˣ)
    rw [Units.val_one, ← hBA] at h
    have hd := h.comp_hasDerivAt t hM
    simpa only [inv_one, Units.val_one, ContinuousLinearMap.mulLeftRight_apply,
      one_mul, mul_one, neg_apply, Function.comp_def] using hd
  have h := PeriodDomainGeometryFA_hasDerivAt_comp hA
    (PeriodDomainGeometryFA_hasDerivAt_comp hI hB)
  convert h using 1
  rw [hBA, Ring.inverse_one]
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, map_add, map_sub, map_neg]
  abel

/-- The product rule for a mixed real Hessian in a normed algebra. -/
theorem PeriodDomainGeometryFA_hessian_mul
    {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R]
    (g h : E → R) (z v w : E)
    (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    fderiv ℝ (fderiv ℝ (fun x ↦ g x * h x)) z w v =
      g z * fderiv ℝ (fderiv ℝ h) z w v +
      fderiv ℝ g z w * fderiv ℝ h z v +
      fderiv ℝ g z v * fderiv ℝ h z w +
      fderiv ℝ (fderiv ℝ g) z w v * h z := by
  have he : (fun x ↦ fderiv ℝ (fun y ↦ g y * h y) x v) =ᶠ[𝓝 z]
      (fun x ↦ g x * fderiv ℝ h x v + fderiv ℝ g x v * h x) := by
    filter_upwards [hg.eventually (by norm_num), hh.eventually (by norm_num)] with x hx hy
    rw [fderiv_fun_mul' (hx.differentiableAt (by norm_num))
      (hy.differentiableAt (by norm_num))]
    rfl
  have hdg := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).clm_apply (differentiableAt_const v)
  have hdh := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).clm_apply (differentiableAt_const v)
  have h₁ := (hg.differentiableAt (by norm_num)).mul hdh
  have h₂ := hdg.mul (hh.differentiableAt (by norm_num))
  simp only [Pi.mul_def] at h₁ h₂
  rw [← PeriodDomainGeometryFA_derivative_eval _ z v w (hg.mul hh), he.fderiv_eq,
    fderiv_fun_add h₁ h₂,
    fderiv_fun_mul' (hg.differentiableAt (by norm_num)) hdh,
    fderiv_fun_mul' hdg (hh.differentiableAt (by norm_num))]
  change (g z * fderiv ℝ (fun x ↦ fderiv ℝ h x v) z w +
    fderiv ℝ g z w * fderiv ℝ h z v) +
    (fderiv ℝ g z v * fderiv ℝ h z w +
      fderiv ℝ (fun x ↦ fderiv ℝ g x v) z w * h z) = _
  rw [PeriodDomainGeometryFA_derivative_eval h z v w hh,
    PeriodDomainGeometryFA_derivative_eval g z v w hg]
  abel

/-- The diagonal block of a projection Hessian is determined by its first derivatives. -/
theorem PeriodDomainGeometryFA_projection_hessian
    {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R]
    (P : E → R) (z v w : E) (hP : ContDiffAt ℝ 2 P z)
    (hid : ∀ᶠ x in 𝓝 z, P x * P x = P x) :
    P z * (fderiv ℝ (fderiv ℝ P) z w v) * P z =
      -(P z * (fderiv ℝ P z w * fderiv ℝ P z v +
        fderiv ℝ P z v * fderiv ℝ P z w) * P z) := by
  have he : (fun x ↦ P x * P x) =ᶠ[𝓝 z] P := hid
  have h := PeriodDomainGeometryFA_hessian_mul P P z v w hP hP
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq] at h
  have hz : P z * P z = P z := hid.self_of_nhds
  have hm := congrArg (fun a ↦ P z * a * P z) h
  have hl (K : R) : P z * (P z * K) * P z = P z * K * P z := by
    rw [← mul_assoc (P z) (P z), hz]
  have hr (K : R) : P z * (K * P z) * P z = P z * K * P z := by
    rw [mul_assoc (P z) (K * P z), mul_assoc K, hz, ← mul_assoc]
  simp only [mul_add, add_mul, hl, hr] at hm ⊢
  exact eq_neg_of_add_eq_zero_left (by linear_combination (norm := noncomm_ring) -hm)

/-- Hodge step projections of a holomorphic period map have real second derivatives. -/
theorem PeriodDomainGeometryFA_obl_contDiffAt
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) (r : ℤ) :
    ContDiffAt ℝ 2 (fun w ↦ PeriodDomainGeometryGeo_obl Q (Φ w) r) z := by
  obtain ⟨m, W, F, hWo, hzW, hWU, hFω, hFinj, hFrange⟩ :=
    PeriodDomainGeometryGeo_frame_data Φ hz (hhol r)
  exact PeriodDomainGeometryGeo_contDiffAt_obl Φ hWo hzW
    (fun w hw ↦ hD w (hWU hw))
    (((hFω.contDiffAt (hWo.mem_nhds hzW)).restrict_scalars ℝ).of_le le_top)
    hFinj hFrange

/-- A Hodge step projection is idempotent as a Euclidean operator. -/
theorem PeriodDomainGeometryFA_obl_idempotent
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) (r : ℤ) :
    PeriodDomainGeometryGeo_obl Q G r * PeriodDomainGeometryGeo_obl Q G r =
      PeriodDomainGeometryGeo_obl Q G r := by
  have hc : IsCompl (G r) (((Q.baseChange ℂ).orthogonal (G r)).map (sigmaQ V)) := by
    rw [PeriodDomainGeometryGeo_orth_eq (PeriodDomainGeometryGeo_mem_compactDual hG) r]
    exact hG.1.hodge.isCompl r
  have he : PeriodDomainGeometryGeo_obl Q G r =
      PeriodDomainGeometryGeo_theta V ((G r).projection _ hc) := by
    rw [PeriodDomainGeometryGeo_obl, PeriodDomainGeometryGeo_theta_hodgeProjection]
  rw [he, ← map_mul, (Submodule.isIdempotentElem_projection hc).eq]

/-- The diagonal second variation of a Hodge step projection. -/
theorem PeriodDomainGeometryFA_obl_hessian
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U)
    (r : ℤ) (v w : ℂ) :
    let P := fun x ↦ PeriodDomainGeometryGeo_obl Q (Φ x) r
    P z * (fderiv ℝ (fderiv ℝ P) z w v) * P z =
      -(P z * (fderiv ℝ P z w * fderiv ℝ P z v +
        fderiv ℝ P z v * fderiv ℝ P z w) * P z) := by
  apply PeriodDomainGeometryFA_projection_hessian
    _ z v w (PeriodDomainGeometryFA_obl_contDiffAt Φ hhol hD hz r)
  filter_upwards [hU.mem_nhds hz] with x hx
  exact PeriodDomainGeometryFA_obl_idempotent (hD x hx) r

/-- Cauchy--Schwarz for the standard complex matrix trace pairing. -/
theorem PeriodDomainGeometryFA_trace_cauchy_schwarz
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    ‖Matrix.trace (Aᴴ * B)‖ ^ 2 ≤
      (Matrix.trace (Aᴴ * A)).re * (Matrix.trace (Bᴴ * B)).re := by
  letI : SeminormedAddCommGroup (Matrix ι ι ℂ) :=
    Matrix.toMatrixSeminormedAddCommGroup ι 1 Matrix.PosSemidef.one
  letI : InnerProductSpace ℂ (Matrix ι ι ℂ) :=
    Matrix.toMatrixInnerProductSpace ι 1 Matrix.PosSemidef.one
  have h := inner_mul_inner_self_le (𝕜 := ℂ) A B
  rw [norm_inner_symm B A] at h
  change ‖Matrix.trace (B * 1 * Aᴴ)‖ * ‖Matrix.trace (B * 1 * Aᴴ)‖ ≤
    (Matrix.trace (A * 1 * Aᴴ)).re * (Matrix.trace (B * 1 * Bᴴ)).re at h
  simpa only [mul_one, Matrix.trace_mul_comm B Aᴴ, Matrix.trace_mul_comm A Aᴴ,
    Matrix.trace_mul_comm B Bᴴ, pow_two] using h

/-- A Gram factor transports the full sesquilinear matrix trace pairing. -/
theorem PeriodDomainGeometryFA_trace_pairing_normalize
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S A B : Matrix ι ι ℂ) (hS : IsUnit S) :
    Matrix.trace ((Sᴴ * S)⁻¹ * Aᴴ * (Sᴴ * S) * B) =
      Matrix.trace ((S * A * S⁻¹)ᴴ * (S * B * S⁻¹)) := by
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hS
  rw [← PeriodDomainGeometryFA_adjoint_normalize S A hS]
  have he (J : Matrix ι ι ℂ) :
      (S * J * S⁻¹) * (S * B * S⁻¹) = S * (J * B) * S⁻¹ := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left S _ hd]
  rw [he, Matrix.trace_mul_cycle S _ S⁻¹, Matrix.nonsing_inv_mul S hd, one_mul]

/-- Cauchy--Schwarz for a positive definite Hodge Gram matrix. -/
theorem PeriodDomainGeometryFA_metric_trace_cauchy_schwarz
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℂ}
    (hN : N.PosDef) (A B : Matrix ι ι ℂ) :
    ‖Matrix.trace (N⁻¹ * Aᴴ * N * B)‖ ^ 2 ≤
      (Matrix.trace (N⁻¹ * Aᴴ * N * A)).re *
        (Matrix.trace (N⁻¹ * Bᴴ * N * B)).re := by
  obtain ⟨S, hS, rfl⟩ := PeriodDomainGeometryFA_posDef_factor hN
  rw [PeriodDomainGeometryFA_trace_pairing_normalize S A B hS,
    PeriodDomainGeometryFA_trace_norm_normalize S A hS,
    PeriodDomainGeometryFA_trace_norm_normalize S B hS]
  exact PeriodDomainGeometryFA_trace_cauchy_schwarz _ _

/-- Cyclicity turns the nested commutator trace into the commutator square. -/
theorem PeriodDomainGeometryFA_trace_nested_commutator
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Matrix.trace (B * ((A * B - B * A) * A - A * (A * B - B * A))) =
      Matrix.trace ((A * B - B * A) * (A * B - B * A)) := by
  rw [mul_sub, Matrix.trace_sub,
    ← Matrix.mul_assoc B (A * B - B * A) A,
    Matrix.trace_mul_cycle B (A * B - B * A) A,
    ← Matrix.mul_assoc B A (A * B - B * A),
    ← Matrix.trace_sub, ← sub_mul]

/-- An adjoint commutator is self-adjoint in its positive definite Gram metric. -/
theorem PeriodDomainGeometryFA_metric_commutator_selfadjoint
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℂ}
    (hN : N.PosDef) (A : Matrix ι ι ℂ) :
    let C := A * (N⁻¹ * Aᴴ * N) - (N⁻¹ * Aᴴ * N) * A
    N⁻¹ * Cᴴ * N = C := by
  have hd := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  dsimp only
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose,
    hN.isHermitian.eq, mul_sub, sub_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left N _ hd, Matrix.nonsing_inv_mul N hd, mul_one]

/-- The Hodge norm of the adjoint commutator is its ordinary trace square. -/
theorem PeriodDomainGeometryFA_commutator_norm_trace
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    let C := PeriodDomainGeometryAst_commutator n Q G X
    let e := LinearMap.toMatrix (Module.finBasis ℂ (ℂ ⊗[ℚ] V))
      (Module.finBasis ℂ (ℂ ⊗[ℚ] V))
    d1b_gsNormSq n Q G C = (Matrix.trace (e C * e C)).re := by
  classical
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (ℂ ⊗[ℚ] V))
  let N := (d1b_gram n Q G)ᵀ
  have hN : N.PosDef := (PeriodDomainGeometryFA_gram_posDef hG).transpose
  have he : e (PeriodDomainGeometryAst_hodgeAdjoint n Q G X) =
      N⁻¹ * (e X)ᴴ * N :=
    (LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)).apply_symm_apply _
  have hc : e (PeriodDomainGeometryAst_commutator n Q G X) =
      e X * (N⁻¹ * (e X)ᴴ * N) - (N⁻¹ * (e X)ᴴ * N) * e X := by
    simp only [PeriodDomainGeometryAst_commutator, map_sub, map_mul, he]
  change (Matrix.trace (N⁻¹ * (e (PeriodDomainGeometryAst_commutator n Q G X))ᴴ * N *
    e (PeriodDomainGeometryAst_commutator n Q G X))).re = _
  change _ = (Matrix.trace (e (PeriodDomainGeometryAst_commutator n Q G X) *
    e (PeriodDomainGeometryAst_commutator n Q G X))).re
  rw [hc, PeriodDomainGeometryFA_metric_commutator_selfadjoint hN (e X)]

/-- The mixed Hessian of operator inversion at the identity. -/
theorem PeriodDomainGeometryFA_hessian_inverse_one
    {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (P : E → R) (z v w : E) (hP : ContDiffAt ℝ 2 P z) (hz : P z = 1) :
    fderiv ℝ (fderiv ℝ (fun x ↦ Ring.inverse (P x))) z w v =
      fderiv ℝ P z w * fderiv ℝ P z v +
      fderiv ℝ P z v * fderiv ℝ P z w - fderiv ℝ (fderiv ℝ P) z w v := by
  have hi : ContDiffAt ℝ 2 Ring.inverse (P z) := by
    rw [hz]
    exact contDiffAt_ringInverse ℝ (1 : Rˣ)
  have hd : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R 1 1) (P z) := by
    rw [hz]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Rˣ)
  have hdi (u : E) : fderiv ℝ (fun x ↦ Ring.inverse (P x)) z u =
      -fderiv ℝ P z u := by
    have hh := hd.comp z (hP.differentiableAt (by norm_num)).hasFDerivAt
    rw [show (fun x ↦ Ring.inverse (P x)) = Ring.inverse ∘ P from rfl, hh.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, one_mul, mul_one]
  have he : (fun x ↦ P x * Ring.inverse (P x)) =ᶠ[𝓝 z] fun _ ↦ (1 : R) := by
    have hu : IsUnit (P z) := hz ▸ isUnit_one
    filter_upwards [hP.continuousAt (Units.isOpen.mem_nhds hu)] with x hx
    exact Ring.mul_inverse_cancel _ hx
  have h := PeriodDomainGeometryFA_hessian_mul P (fun x ↦ Ring.inverse (P x))
    z v w hP (hi.comp z hP)
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq] at h
  simp only [fderiv_fun_const, fderiv_zero, Pi.zero_apply, ContinuousLinearMap.zero_apply, hz, Ring.inverse_one, one_mul, mul_one,
    hdi, mul_neg] at h
  linear_combination (norm := noncomm_ring) -h

/-- The real Laplacian product rule in a possibly noncommutative algebra. -/
theorem PeriodDomainGeometryFA_laplacian_mul
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (g h : ℂ → R) (z : ℂ) (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    Δ (fun x ↦ g x * h x) z = g z * Δ h z + Δ g z * h z +
      2 * (fderiv ℝ g z 1 * fderiv ℝ h z 1 +
        fderiv ℝ g z Complex.I * fderiv ℝ h z Complex.I) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [PeriodDomainGeometryFA_hessian_mul g h z 1 1 hg hh,
    PeriodDomainGeometryFA_hessian_mul g h z Complex.I Complex.I hg hh]
  noncomm_ring

/-- The Laplacian of inversion at an identity-valued operator. -/
theorem PeriodDomainGeometryFA_laplacian_inverse_one
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (P : ℂ → R) (z : ℂ) (hP : ContDiffAt ℝ 2 P z) (hz : P z = 1) :
    Δ (fun x ↦ Ring.inverse (P x)) z =
      2 * (fderiv ℝ P z 1 * fderiv ℝ P z 1 +
        fderiv ℝ P z Complex.I * fderiv ℝ P z Complex.I) - Δ P z := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [PeriodDomainGeometryFA_hessian_inverse_one P z 1 1 hP hz,
    PeriodDomainGeometryFA_hessian_inverse_one P z Complex.I Complex.I hP hz]
  noncomm_ring

/-- The Laplacian of a frame multiplied by an inverse change-of-splitting operator. -/
theorem PeriodDomainGeometryFA_laplacian_mul_inverse_one
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (F H : ℂ → R) (z : ℂ) (hF : ContDiffAt ℝ 2 F z)
    (hH : ContDiffAt ℝ 2 H z) (hz : H z = 1) :
    Δ (fun x ↦ F x * Ring.inverse (H x)) z =
      Δ F z - 2 * (fderiv ℝ F z 1 * fderiv ℝ H z 1 +
        fderiv ℝ F z Complex.I * fderiv ℝ H z Complex.I) +
      F z * (2 * (fderiv ℝ H z 1 * fderiv ℝ H z 1 +
        fderiv ℝ H z Complex.I * fderiv ℝ H z Complex.I) - Δ H z) := by
  have hi : ContDiffAt ℝ 2 Ring.inverse (H z) := by
    rw [hz]
    exact contDiffAt_ringInverse ℝ (1 : Rˣ)
  have hd : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R 1 1) (H z) := by
    rw [hz]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Rˣ)
  have hdi (u : ℂ) : fderiv ℝ (fun x ↦ Ring.inverse (H x)) z u =
      -fderiv ℝ H z u := by
    have hh := hd.comp z (hH.differentiableAt (by norm_num)).hasFDerivAt
    rw [show (fun x ↦ Ring.inverse (H x)) = Ring.inverse ∘ H from rfl, hh.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, one_mul, mul_one]
  rw [PeriodDomainGeometryFA_laplacian_mul F (fun x ↦ Ring.inverse (H x)) z hF (hi.comp z hH),
    PeriodDomainGeometryFA_laplacian_inverse_one H z hH hz, hz, Ring.inverse_one,
    hdi, hdi, mul_one]
  noncomm_ring

/-- The holomorphic and antiholomorphic frame jets give the mixed projection term. -/
theorem PeriodDomainGeometryFA_split_frame_laplacian_algebra
    {R : Type*} [Ring R] [Algebra ℂ R] (P A B : R) :
    -2 * (A * P * (A * P + B * (1 - P)) +
      (Complex.I • A) * P * (Complex.I • (A * P) - Complex.I • (B * (1 - P)))) +
      P * (2 * ((A * P + B * (1 - P)) * (A * P + B * (1 - P)) +
        (Complex.I • (A * P) - Complex.I • (B * (1 - P))) *
          (Complex.I • (A * P) - Complex.I • (B * (1 - P))))) =
      4 * (P * B * (1 - P) * A * P - (1 - P) * A * P * B * (1 - P)) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, smul_neg, neg_smul, smul_smul, Complex.I_mul_I, neg_one_smul, one_smul]
  noncomm_ring

/-- The second variation of a projection expressed using two harmonic frames. -/
theorem PeriodDomainGeometryFA_split_frame_laplacian
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (F K : ℂ → R) (z : ℂ) (P A B : R)
    (hF : ContDiffAt ℝ 2 F z) (hK : ContDiffAt ℝ 2 K z)
    (hFz : F z = 1) (hKz : K z = 1)
    (hF1 : fderiv ℝ F z 1 = A) (hFI : fderiv ℝ F z Complex.I = Complex.I • A)
    (hK1 : fderiv ℝ K z 1 = B) (hKI : fderiv ℝ K z Complex.I = -Complex.I • B)
    (hΔF : Δ F z = 0) (hΔK : Δ K z = 0) :
    Δ (fun w ↦ F w * P * Ring.inverse (F w * P + K w * (1 - P))) z =
      4 * (P * B * (1 - P) * A * P - (1 - P) * A * P * B * (1 - P)) := by
  let H := fun w ↦ F w * P + K w * (1 - P)
  have hFP : ContDiffAt ℝ 2 (fun w ↦ F w * P) z := hF.mul contDiffAt_const
  have hKP : ContDiffAt ℝ 2 (fun w ↦ K w * (1 - P)) z := hK.mul contDiffAt_const
  have hH : ContDiffAt ℝ 2 H z := hFP.add hKP
  have hHz : H z = 1 := by simp [H, hFz, hKz]
  have hdF (v : ℂ) : fderiv ℝ (fun w ↦ F w * P) z v = fderiv ℝ F z v * P := by
    rw [fderiv_fun_mul' (hF.differentiableAt (by norm_num)) (differentiableAt_const _)]
    simp
  have hdH (v : ℂ) : fderiv ℝ H z v =
      fderiv ℝ F z v * P + fderiv ℝ K z v * (1 - P) := by
    dsimp only [H]
    rw [fderiv_fun_add (hFP.differentiableAt (by norm_num))
      (hKP.differentiableAt (by norm_num)),
      fderiv_fun_mul' (hF.differentiableAt (by norm_num)) (differentiableAt_const _),
      fderiv_fun_mul' (hK.differentiableAt (by norm_num)) (differentiableAt_const _)]
    simp
  have hΔFP : Δ (fun w ↦ F w * P) z = 0 := by
    rw [PeriodDomainGeometryFA_laplacian_mul F (fun _ ↦ P) z hF contDiffAt_const]
    simp [hΔF]
  have hΔH : Δ H z = 0 := by
    rw [show H = (fun w ↦ F w * P) + (fun w ↦ K w * (1 - P)) from rfl,
      hFP.laplacian_add hKP, hΔFP,
      PeriodDomainGeometryFA_laplacian_mul K (fun _ ↦ 1 - P) z hK contDiffAt_const]
    simp [hΔK]
  rw [PeriodDomainGeometryFA_laplacian_mul_inverse_one (fun w ↦ F w * P) H z hFP hH hHz,
    hΔFP, hΔH, hdF, hdF, hdH, hdH, hF1, hFI, hK1, hKI, hFz]
  simpa only [one_mul, sub_zero, zero_sub, neg_smul, neg_mul, smul_mul_assoc, sub_eq_add_neg, neg_zero, zero_add, add_zero]
    using PeriodDomainGeometryFA_split_frame_laplacian_algebra P A B

/-- Two moving frames express the projection onto their complementary images. -/
theorem PeriodDomainGeometryFA_projection_split_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U K : Submodule ℂ E} (hc : IsCompl U K) (T S : E →L[ℂ] E)
    (hc' : IsCompl (U.map T.toLinearMap) (K.map S.toLinearMap))
    (hu : IsUnit (T * (U.projection K hc).toContinuousLinearMap +
      S * (1 - (U.projection K hc).toContinuousLinearMap))) (x : E) :
    (U.map T.toLinearMap).projection (K.map S.toLinearMap) hc' x =
      (T * (U.projection K hc).toContinuousLinearMap *
        Ring.inverse (T * (U.projection K hc).toContinuousLinearMap +
          S * (1 - (U.projection K hc).toContinuousLinearMap))) x := by
  let P := (U.projection K hc).toContinuousLinearMap
  let H := T * P + S * (1 - P)
  let y := Ring.inverse H x
  have hxy : H y = x := by
    change (H * Ring.inverse H) x = x
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  have hyU : P y ∈ U := Submodule.projection_apply_mem hc y
  have hyK : y - P y ∈ K := Submodule.sub_projection_mem hc y
  have hx : x = T (P y) + S (y - P y) := by
    rw [← hxy]
    rfl
  have hTU : T (P y) ∈ U.map T.toLinearMap := ⟨P y, hyU, rfl⟩
  have hSK : S (y - P y) ∈ K.map S.toLinearMap := ⟨y - P y, hyK, rfl⟩
  rw [hx, map_add, Submodule.projection_apply_of_mem_left hc' hTU,
    Submodule.projection_apply_of_mem_right hc' hSK, add_zero]
  change T (P y) = (T * P * Ring.inverse H) (T (P y) + S (y - P y))
  rw [← hx]
  rfl

/-- A period map has a normalized analytic operator frame with its prescribed tangent. -/
theorem PeriodDomainGeometryFA_local_frame
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hhol : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) :
    ∃ (O : Set ℂ) (T : ℂ → (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))))), IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧
      AnalyticOnNhd ℂ T O ∧ T z = 1 ∧
      HasDerivAt T (PeriodDomainGeometryGeo_theta V (d1b_tangent Q Φ z)) z ∧
      ∀ w ∈ O, ∀ p, (Φ w p).map (d1b_euclid V).toLinearMap =
        ((Φ z p).map (d1b_euclid V).toLinearMap).map (T w).toLinearMap := by
  obtain ⟨O, hO, hzO, hOU, hd, hzero, hcell, hnil⟩ :=
    PeriodDomainGeometryGeo_chart_local Φ hU hhol hD hz
  let Y := fun w ↦ (d1b_chartInv Q (Φ z) (d1b_conj (Φ z)) (Φ w) :
    Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ)
  let T := fun w ↦ PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (Y w)))
  refine ⟨O, T, hO, hzO, hOU, ?_, ?_, ?_, ?_⟩
  · intro w hw
    apply PeriodDomainGeometryGeo_analyticAt_theta_expNil
    let L := LinearMap.toContinuousLinearMap
      ((PeriodDomainGeometryGeo_theta V).toLinearMap.comp (d1b_endCoord V).symm.toLinearMap)
    have hY : DifferentiableOn ℂ Y O := fun x hx ↦ (hd x hx).differentiableWithinAt
    exact (L.analyticAt (Y w)).comp (hY.analyticAt (hO.mem_nhds hw))
  · dsimp only [T]
    rw [show Y z = 0 from hzero, map_zero, PeriodDomainGeometryGeo_expNil_zero, map_one]
  · exact PeriodDomainGeometryGeo_hasDerivAt_theta_expNil (hd z hzO) hzero hnil
  · intro w hw p
    rw [← hcell w hw]
    change ((Φ z p).map (e1_expNil ((d1b_endCoord V).symm (Y w)))).map
      (d1b_euclid V).toLinearMap = _
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      LinearEquiv.coe_coe, T, PeriodDomainGeometryGeo_theta_apply,
      LinearEquiv.symm_apply_apply]

/-- The first variation of the projection defined by two normalized frames. -/
theorem PeriodDomainGeometryFA_split_frame_fderiv
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (F K : ℂ → R) (z v : ℂ) (P : R)
    (hF : DifferentiableAt ℝ F z) (hK : DifferentiableAt ℝ K z)
    (hFz : F z = 1) (hKz : K z = 1) :
    fderiv ℝ (fun w ↦ F w * P * Ring.inverse (F w * P + K w * (1 - P))) z v =
      (1 - P) * fderiv ℝ F z v * P - P * fderiv ℝ K z v * (1 - P) := by
  let H := fun w ↦ F w * P + K w * (1 - P)
  have hFP : DifferentiableAt ℝ (fun w ↦ F w * P) z := hF.mul_const P
  have hKP : DifferentiableAt ℝ (fun w ↦ K w * (1 - P)) z := hK.mul_const (1 - P)
  have hH : DifferentiableAt ℝ H z := hFP.add hKP
  have hHz : H z = 1 := by simp [H, hFz, hKz]
  have hd : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R 1 1) (H z) := by
    rw [hHz]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Rˣ)
  have hi := hd.comp z hH.hasFDerivAt
  change fderiv ℝ (fun w ↦ F w * P * (Ring.inverse ∘ H) w) z v = _
  rw [fderiv_fun_mul' hFP hi.differentiableAt, hi.fderiv]
  change (F z * P) * (-(1 * fderiv ℝ H z v * 1)) +
    fderiv ℝ (fun w ↦ F w * P) z v * Ring.inverse (H z) = _
  rw [show H z = 1 from hHz, Ring.inverse_one, hFz]
  have hdH : fderiv ℝ H z v = fderiv ℝ F z v * P + fderiv ℝ K z v * (1 - P) := by
    dsimp only [H]
    rw [fderiv_fun_add hFP hKP, fderiv_fun_mul' hF (differentiableAt_const _),
      fderiv_fun_mul' hK (differentiableAt_const _)]
    simp
  have hdFP : fderiv ℝ (fun w ↦ F w * P) z v = fderiv ℝ F z v * P := by
    rw [fderiv_fun_mul' hF (differentiableAt_const _)]
    simp
  rw [hdH, hdFP]
  noncomm_ring

/-- Real conjugation on operators in Euclidean coordinates.
Source: Deligne, Publ. Math. IHES 40 (1971), §1.1. -/
def PeriodDomainGeometryFA_conjOperator : ((EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))))) →L[ℝ] ((EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))))) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A ↦ PeriodDomainGeometryGeo_theta V
      (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm A))
    map_add' := by
      intro A B
      apply (PeriodDomainGeometryGeo_theta V).symm.injective
      simp only [map_add, AlgEquiv.symm_apply_apply]
      apply LinearMap.ext
      intro x
      simp only [PeriodDomainGeometryGeo_conjMap_apply, LinearMap.add_apply, map_add]
    map_smul' := by
      intro r A
      change PeriodDomainGeometryGeo_theta V
        (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm (r • A))) =
          r • PeriodDomainGeometryGeo_theta V
            (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm A))
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
      apply (PeriodDomainGeometryGeo_theta V).symm.injective
      simp only [map_smul, AlgEquiv.symm_apply_apply]
      apply LinearMap.ext
      intro x
      simp only [PeriodDomainGeometryGeo_conjMap_apply, LinearMap.smul_apply,
        map_smulₛₗ]
      exact congrArg (fun c : ℂ ↦ c • sigmaQ V
        (((PeriodDomainGeometryGeo_theta V).symm A) (sigmaQ V x))) (Complex.conj_ofReal r) }

/-- Analytic frames and their real-linear conjugates give the projection Laplacian. -/
theorem PeriodDomainGeometryFA_analytic_split_laplacian
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (C : R →L[ℝ] R) (hC1 : C 1 = 1)
    (hCI : ∀ A, C (Complex.I • A) = -Complex.I • C A)
    (F : ℂ → R) (z : ℂ) (P : R) (hF : AnalyticAt ℂ F z) (hFz : F z = 1) :
    Δ (fun w ↦ F w * P * Ring.inverse (F w * P + C (F w) * (1 - P))) z =
      4 * (P * C (deriv F z) * (1 - P) * deriv F z * P -
        (1 - P) * deriv F z * P * C (deriv F z) * (1 - P)) := by
  have hs : ContDiffAt ℝ 2 F z := hF.contDiffAt.restrict_scalars ℝ
  have hd (v : ℂ) : fderiv ℝ F z v = v • deriv F z := by
    rw [hF.differentiableAt.fderiv_restrictScalars ℝ]
    exact fderiv_eq_smul_deriv v
  have hds (v : ℂ) : fderiv ℝ (fun w ↦ C (F w)) z v = C (v • deriv F z) := by
    have ht := C.hasFDerivAt.comp z (hs.differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (C ∘ F) z v = _
    rw [ht.fderiv]
    change C (fderiv ℝ F z v) = _
    rw [hd]
  apply PeriodDomainGeometryFA_split_frame_laplacian F (fun w ↦ C (F w)) z P
    (deriv F z) (C (deriv F z)) hs (C.contDiff.contDiffAt.comp z hs) hFz
  · rw [hFz, hC1]
  · rw [hd, one_smul]
  · exact hd Complex.I
  · rw [hds, one_smul]
  · rw [hds, hCI]
  · exact hF.harmonicAt.2.self_of_nhds
  · rw [show (fun w ↦ C (F w)) = C ∘ F from rfl, hs.laplacian_CLM_comp_left]
    change C (Δ F z) = 0
    simp only [hF.harmonicAt.2.self_of_nhds, Pi.zero_apply, map_zero]

/-- Operator conjugation fixes the identity. -/
theorem PeriodDomainGeometryFA_conjOperator_one :
    PeriodDomainGeometryFA_conjOperator (V := V) 1 = 1 := by
  apply (PeriodDomainGeometryGeo_theta V).symm.injective
  change (PeriodDomainGeometryGeo_theta V).symm
    (PeriodDomainGeometryGeo_theta V
      (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm 1))) =
    (PeriodDomainGeometryGeo_theta V).symm 1
  rw [AlgEquiv.symm_apply_apply, map_one]
  apply LinearMap.ext
  intro x
  change sigmaQ V (sigmaQ V x) = x
  exact sigmaQ_involutive V x

/-- Operator conjugation is conjugate-linear for complex scalars. -/
theorem PeriodDomainGeometryFA_conjOperator_smul (c : ℂ) (A : (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))))) :
    PeriodDomainGeometryFA_conjOperator (V := V) (c • A) =
      star c • PeriodDomainGeometryFA_conjOperator (V := V) A := by
  apply (PeriodDomainGeometryGeo_theta V).symm.injective
  change (PeriodDomainGeometryGeo_theta V).symm
    (PeriodDomainGeometryGeo_theta V
      (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm (c • A)))) =
    (PeriodDomainGeometryGeo_theta V).symm
      (star c • PeriodDomainGeometryGeo_theta V
        (PeriodDomainGeometryGeo_conjMap ((PeriodDomainGeometryGeo_theta V).symm A)))
  simp only [map_smul, AlgEquiv.symm_apply_apply]
  apply LinearMap.ext
  intro x
  simp only [PeriodDomainGeometryGeo_conjMap_apply, LinearMap.smul_apply, map_smulₛₗ,
    starRingEnd_apply]

/-- The Hodge step operator is the projection onto the corresponding Euclidean subspace. -/
theorem PeriodDomainGeometryFA_obl_eq_projection
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) (r : ℤ) :
    PeriodDomainGeometryGeo_obl Q G r =
      (((G r).map (d1b_euclid V).toLinearMap).projection
        (((G (n - r + 1)).map (sigmaQ V)).map (d1b_euclid V).toLinearMap)
        (Submodule.isCompl_map (d1b_euclid V) (hG.1.hodge.isCompl r))).toContinuousLinearMap := by
  have he := PeriodDomainGeometryGeo_theta_projection_of (hG.1.hodge.isCompl r)
    (PeriodDomainGeometryGeo_obl_facts hG r).1 (PeriodDomainGeometryGeo_obl_facts hG r).2
  rw [← he]
  apply ContinuousLinearMap.ext
  intro v
  exact PeriodDomainGeometryGeo_theta_projection_apply _ v

/-- Transport of a subspace image to Euclidean operator coordinates. -/
theorem PeriodDomainGeometryFA_map_theta
    (W : Submodule ℂ (ℂ ⊗[ℚ] V)) (A : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    (W.map A).map (d1b_euclid V).toLinearMap =
      (W.map (d1b_euclid V).toLinearMap).map (PeriodDomainGeometryGeo_theta V A).toLinearMap := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe, PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply]

/-- Subspace images commute with real conjugation of endomorphisms. -/
theorem PeriodDomainGeometryFA_conjMap_submodule
    (W : Submodule ℂ (ℂ ⊗[ℚ] V)) (A : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    (W.map A).map (sigmaQ V) =
      (W.map (sigmaQ V)).map (PeriodDomainGeometryGeo_conjMap A) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.coe_comp, Function.comp_apply,
    PeriodDomainGeometryGeo_conjMap_apply, sigmaQ_involutive]

/-- A Hodge step projection in a frame and its conjugate splitting. -/
theorem PeriodDomainGeometryFA_obl_split_frame
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
    {G G' : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (hG' : G' ∈ d1_PeriodDomain n Q f) (T : (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) →L[ℂ] (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))))
    (hmap : ∀ p, (G' p).map (d1b_euclid V).toLinearMap =
      ((G p).map (d1b_euclid V).toLinearMap).map T.toLinearMap) (r : ℤ)
    (hu : IsUnit (T * PeriodDomainGeometryGeo_obl Q G r +
      PeriodDomainGeometryFA_conjOperator T * (1 - PeriodDomainGeometryGeo_obl Q G r))) :
    PeriodDomainGeometryGeo_obl Q G' r =
      T * PeriodDomainGeometryGeo_obl Q G r *
        Ring.inverse (T * PeriodDomainGeometryGeo_obl Q G r +
          PeriodDomainGeometryFA_conjOperator T * (1 - PeriodDomainGeometryGeo_obl Q G r)) := by
  let e := (d1b_euclid V).toLinearMap
  have hOriginal (p : ℤ) : G' p = (G p).map ((PeriodDomainGeometryGeo_theta V).symm T) := by
    apply Submodule.map_injective_of_injective (d1b_euclid V).injective
    rw [PeriodDomainGeometryFA_map_theta, AlgEquiv.apply_symm_apply]
    exact hmap p
  have hbar : ((G' (n - r + 1)).map (sigmaQ V)).map e =
      (((G (n - r + 1)).map (sigmaQ V)).map e).map
        (PeriodDomainGeometryFA_conjOperator T).toLinearMap := by
    rw [hOriginal, PeriodDomainGeometryFA_conjMap_submodule]
    exact PeriodDomainGeometryFA_map_theta _ _
  have hc := Submodule.isCompl_map (d1b_euclid V) (hG.1.hodge.isCompl r)
  have hc' := Submodule.isCompl_map (d1b_euclid V) (hG'.1.hodge.isCompl r)
  change IsCompl ((G' r).map e) (((G' (n - r + 1)).map (sigmaQ V)).map e) at hc'
  rw [hmap, hbar] at hc'
  rw [PeriodDomainGeometryFA_obl_eq_projection hG] at hu ⊢
  apply ContinuousLinearMap.ext
  intro v
  have hp := PeriodDomainGeometryFA_projection_split_inverse hc T
    (PeriodDomainGeometryFA_conjOperator T) hc' hu v
  rw [PeriodDomainGeometryFA_obl_eq_projection hG']
  change (((G' r).map e).projection (((G' (n - r + 1)).map (sigmaQ V)).map e) _) v = _
  dsimp only [e] at hbar ⊢
  simpa only [hmap, hbar] using hp

end HodgeLean.Foundations.Program
