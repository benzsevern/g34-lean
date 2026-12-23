module

public import HodgeLean.Foundations.Program.HeckeSpreadingProofsPart1

@[expose] public section

noncomputable section
open scoped Matrix TensorProduct
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma hk_conj_smul_basis (c : ℂ) (p : hk_ι) :
    b2_conj b60_Lattice (c • b60_basis p) = (starRingEnd ℂ c) • b60_basis p := by
  rw [b60_basis, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

lemma hk_toC_conj (g : Matrix hk_ι hk_ι ℝ) (x) :
    b2_conj b60_Lattice (hk_toC g x) = hk_toC g (b2_conj b60_Lattice x) := by
  conv_lhs => rw [← b60_basis.sum_repr x]
  conv_rhs => rw [← b60_basis.sum_repr x]
  simp only [map_sum, hk_conj_smul_basis, map_smul, hk_toC_basis, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal]


lemma hk_sqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

lemma hk_F_eig_dims (z : Fin 9 → ℂ) :
    Module.finrank ℂ ↥(b60_F z ⊓ Module.End.eigenspace b60_omegaC
      (-Complex.I * (Real.sqrt 3 : ℂ))) = 3 ∧
    Module.finrank ℂ ↥(b60_F z ⊓ Module.End.eigenspace b60_omegaC
      (Complex.I * (Real.sqrt 3 : ℂ))) = 3 := by
  set Vm := Module.End.eigenspace b60_omegaC (-Complex.I * (Real.sqrt 3 : ℂ))
  set Vp := Module.End.eigenspace b60_omegaC (Complex.I * (Real.sqrt 3 : ℂ))
  have hli := b60_frame_independent z
  have hsub (a : Fin 2) : LinearIndependent ℂ (fun i : Fin 3 => b60_frame z (a, i)) := by
    simpa only [Function.comp_def] using hli.comp (fun i : Fin 3 => (a, i))
      (by intro i j h; exact congrArg Prod.snd h)
  have hmem (a : Fin 2) (i : Fin 3) : b60_frame z (a, i) ∈ b60_F z :=
    Submodule.subset_span ⟨(a, i), rfl⟩
  have hNle : Submodule.span ℂ (Set.range fun i : Fin 3 => b60_frame z (0, i)) ≤ b60_F z ⊓ Vm := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨hmem 0 i, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [b60_omegaC_frame]
    simp
  have hPle : Submodule.span ℂ (Set.range fun i : Fin 3 => b60_frame z (1, i)) ≤ b60_F z ⊓ Vp := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨hmem 1 i, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [b60_omegaC_frame]
    simp
  have hN := Submodule.finrank_mono hNle
  have hP := Submodule.finrank_mono hPle
  rw [finrank_span_eq_card (hsub 0), Fintype.card_fin] at hN
  rw [finrank_span_eq_card (hsub 1), Fintype.card_fin] at hP
  have hdisj : (b60_F z ⊓ Vm) ⊓ (b60_F z ⊓ Vp) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨-, hx1⟩, ⟨-, hx2⟩⟩
    replace hx1 := Module.End.mem_eigenspace_iff.mp hx1
    replace hx2 := Module.End.mem_eigenspace_iff.mp hx2
    rw [Submodule.mem_bot]
    have h : (2 * Complex.I * (Real.sqrt 3 : ℂ)) • x = 0 := by
      rw [show (2 * Complex.I * (Real.sqrt 3 : ℂ)) • x =
        (Complex.I * (Real.sqrt 3 : ℂ)) • x - (-Complex.I * (Real.sqrt 3 : ℂ)) • x by module,
        ← hx1, ← hx2, sub_self]
    exact (smul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hk_sqrt3_ne)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (b60_F z ⊓ Vm) (b60_F z ⊓ Vp)
  rw [hdisj, finrank_bot] at hsum
  have hle : Module.finrank ℂ ↥((b60_F z ⊓ Vm) ⊔ (b60_F z ⊓ Vp)) ≤ 6 := by
    have := Submodule.finrank_mono (sup_le (inf_le_left : b60_F z ⊓ Vm ≤ b60_F z)
      (inf_le_left : b60_F z ⊓ Vp ≤ b60_F z))
    rwa [b60_F, finrank_span_eq_card hli] at this
  omega

open scoped ComplexOrder in
lemma hk_exists_normalizer {m : Type*} [Fintype m] [DecidableEq m] {K : Matrix m m ℂ}
    (hK : K.PosDef) : ∃ P : Matrix m m ℂ, Pᴴ * K * P = 1 := by
  set U : Matrix m m ℂ := (hK.1.eigenvectorUnitary : Matrix m m ℂ)
  set d : m → ℝ := hK.1.eigenvalues
  have hd : ∀ i, 0 < d i := hK.eigenvalues_pos
  have hspec : K = U * Matrix.diagonal (fun i => (d i : ℂ)) * star U := by
    have := hK.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  refine ⟨U * Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)), ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, hspec]
  have hs : star (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) = fun i => ((Real.sqrt (d i))⁻¹ : ℂ) := by
    funext i; simp [Complex.conj_ofReal]
  rw [hs, ← Matrix.star_eq_conjTranspose]
  calc Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) * star U *
        (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U) *
        (U * Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)))
      = Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) * (star U * U) *
        Matrix.diagonal (fun i => (d i : ℂ)) * (star U * U) *
        Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hUU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      have h1 : (Real.sqrt (d i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hd i)).ne'
      have h2 : ((Real.sqrt (d i) : ℂ)) ^ 2 = d i := by
        exact_mod_cast Real.sq_sqrt (hd i).le
      field_simp
      rw [h2]

open scoped ComplexOrder in
lemma hk_one_sub_mul_conj_posDef {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : (1 - Aᴴ * A).PosDef) :
    (1 - A * Aᴴ).PosDef := by
  have hinv := hA.inv
  have hM : (1 + A * (1 - Aᴴ * A)⁻¹ * Aᴴ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hinv.posSemidef.mul_mul_conjTranspose_same A)
  have hu : IsUnit (1 - Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have heq : (1 - A * Aᴴ) * (1 + A * (1 - Aᴴ * A)⁻¹ * Aᴴ) = 1 := by
    have e : (1 - A * Aᴴ) * (1 + A * (1 - Aᴴ * A)⁻¹ * Aᴴ) =
        1 - A * Aᴴ + A * ((1 - Aᴴ * A) * (1 - Aᴴ * A)⁻¹) * Aᴴ := by
      noncomm_ring
    rw [e, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    abel
  have := hM.inv
  rwa [Matrix.inv_eq_left_inv heq] at this

/-- The signature matrix `diag(1, 1, 1, -1, -1, -1)` on `Fin 3 ⊕ Fin 3`.
Source: `hermSignature_diag_F1569` (signature `(3, 3)` of `b60_H`). -/
def hk_eps : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := Matrix.fromBlocks 1 0 0 (-1)

example : hk_eps (Sum.inl 0) (Sum.inl 0) = 1 := by simp [hk_eps]

lemma hk_Gamma_unitary {A P S : Matrix (Fin 3) (Fin 3) ℂ}
    (hP : Pᴴ * (1 - Aᴴ * A) * P = 1) (hS : Sᴴ * (1 - A * Aᴴ) * S = 1) :
    (Matrix.fromBlocks P (Aᴴ * S) (A * P) S)ᴴ * hk_eps *
      Matrix.fromBlocks P (Aᴴ * S) (A * P) S = hk_eps := by
  rw [hk_eps, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  congr 1
  · rw [← hP]; noncomm_ring
  · noncomm_ring
  · noncomm_ring
  · rw [← hS]; noncomm_ring

/-- The normalized eigenbasis indexed by `Fin 2 × (Fin 3 ⊕ Fin 3)`: `(0, u)` spans the
`-i√3`-eigenspace and `(1, u)` the `i√3`-eigenspace; `inl` are the positive and `inr` the
negative directions of the Hermitian form.
Source: `b60c_eigenBasis`; Mathlib `finSumFinEquiv`. -/
def hk_B : Module.Basis (Fin 2 × (Fin 3 ⊕ Fin 3)) ℂ (ℂ ⊗[ℤ] b60_Lattice) :=
  b60c_eigenBasis.reindex (Equiv.prodCongr (Equiv.refl _) (finSumFinEquiv (m := 3) (n := 3)).symm)

lemma hk_B_apply (a : Fin 2) (u : Fin 3 ⊕ Fin 3) :
    hk_B (a, u) = b60_eigen (if a = 0 then -1 else 1) (finSumFinEquiv u) := by
  simp [hk_B]

example : hk_B (0, Sum.inl 0) = b60_eigen (-1) 0 := by
  rw [hk_B_apply]; rfl

/-- The diagonal of `hk_eps`: `1` on `inl`, `-1` on `inr`.
Source: `hk_eps`; `hermSignature_diag_F1569`. -/
def hk_epsd : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)

example : hk_epsd (Sum.inr 0) = -1 := rfl

lemma hk_eps_eq : hk_eps = Matrix.diagonal hk_epsd := by
  rw [hk_eps]
  ext (i | i) (j | j) <;> simp [hk_epsd, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma hk_epsd_eq (u : Fin 3 ⊕ Fin 3) :
    (if (finSumFinEquiv u).val < 3 then (1 : ℂ) else -1) = hk_epsd u := by
  rcases u with k | k
  · rw [finSumFinEquiv_apply_left]; simp [hk_epsd]
  · rw [finSumFinEquiv_apply_right]; simp [hk_epsd]

lemma hk_sign_cases (a : Fin 2) : (if a = 0 then (-1 : ℂ) else 1) = 1 ∨
    (if a = 0 then (-1 : ℂ) else 1) = -1 := by
  fin_cases a <;> simp

lemma hk_B_E (x y : Fin 2 × (Fin 3 ⊕ Fin 3)) :
    b60_E.baseChange ℂ (hk_B x) (hk_B y) =
      if x.2 = y.2 then hk_epsd x.2 * (((if y.1 = 0 then -1 else 1) -
        (if x.1 = 0 then -1 else 1)) / (Complex.I * (Real.sqrt 3 : ℂ))) else 0 := by
  rw [hk_B_apply, hk_B_apply, b60_pairing_eigen]
  by_cases h : x.2 = y.2
  · simp only [h, ↓reduceIte]
    rw [b60c_normalized_diagonal, hk_epsd_eq]
  · have h' : finSumFinEquiv x.2 ≠ finSumFinEquiv y.2 := fun h' => h (finSumFinEquiv.injective h')
    simp only [h, h', ↓reduceIte]

lemma hk_B_conj (a : Fin 2) (u : Fin 3 ⊕ Fin 3) :
    b2_conj b60_Lattice (hk_B (a, u)) = hk_B (if a = 0 then 1 else 0, u) := by
  rw [hk_B_apply, hk_B_apply, b60_conj_eigen _ (hk_sign_cases a)]
  congr 1
  fin_cases a <;> simp

lemma hk_B_omega (a : Fin 2) (u : Fin 3 ⊕ Fin 3) :
    b60_omegaC (hk_B (a, u)) =
      ((if a = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) • hk_B (a, u) := by
  rw [hk_B_apply, b60_omegaC_eigen _ (hk_sign_cases a)]

/-- The block matrix `diag(Γ, Γ̄)` in the eigenbasis `hk_B`.
Source: the real structure of `ℂ ⊗ b60_Lattice` (conjugation exchanges the eigenspaces,
`b60_conj_eigen`). -/
def hk_blk (Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) :
    Matrix (Fin 2 × (Fin 3 ⊕ Fin 3)) (Fin 2 × (Fin 3 ⊕ Fin 3)) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then
    (if x.1 = 0 then Γ x.2 y.2 else starRingEnd ℂ (Γ x.2 y.2)) else 0

example : hk_blk 1 = 1 := by
  ext x y
  simp only [hk_blk, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- The complex-linear map of `ℂ ⊗ b60_Lattice` acting by `Γ` on the `-i√3`-eigenspace and by
`Γ̄` on the `i√3`-eigenspace.
Source: `Matrix.toLin` in the basis `hk_B`. -/
def hk_G (Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) :
    (ℂ ⊗[ℤ] b60_Lattice) →ₗ[ℂ] (ℂ ⊗[ℤ] b60_Lattice) :=
  Matrix.toLin hk_B hk_B (hk_blk Γ)

example : hk_G 1 = LinearMap.id := by
  rw [hk_G, show hk_blk 1 = 1 by
    ext x y
    simp only [hk_blk, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all, Matrix.toLin_one]

/-- The coefficient of `hk_G Γ` from `(b, v)` to `(b, u)`: `Γ u v` on the `-i√3`-eigenspace and
its conjugate on the `i√3`-eigenspace.
Source: `hk_blk`. -/
def hk_coef (Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (b : Fin 2) (u v : Fin 3 ⊕ Fin 3) : ℂ :=
  if b = 0 then Γ u v else starRingEnd ℂ (Γ u v)

example (Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (u v : Fin 3 ⊕ Fin 3) :
    hk_coef Γ 0 u v = Γ u v := rfl

lemma hk_G_B (Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (b : Fin 2) (v : Fin 3 ⊕ Fin 3) :
    hk_G Γ (hk_B (b, v)) = ∑ u, hk_coef Γ b u v • hk_B (b, u) := by
  rw [hk_G, Matrix.toLin_self, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp [hk_blk, hk_coef]
  · intro a _ hab
    refine Finset.sum_eq_zero fun u _ => ?_
    simp [hk_blk, hab]
  · simp

lemma hk_Gamma_entries {Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ}
    (hΓ : Γᴴ * hk_eps * Γ = hk_eps) (v w : Fin 3 ⊕ Fin 3) :
    ∑ u, starRingEnd ℂ (Γ u v) * hk_epsd u * Γ u w = if v = w then hk_epsd v else 0 := by
  have := congrFun (congrFun hΓ v) w
  rw [hk_eps_eq] at this
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    RCLike.star_def, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [← this]

/-- The pairing constant `(t - s) / (i √3)` between the eigenvalue signs `s` of `a` and `t` of
`b`.
Source: `b60_pairing_eigen`. -/
def hk_kappa (a b : Fin 2) : ℂ :=
  ((if b = 0 then -1 else 1) - (if a = 0 then -1 else 1)) / (Complex.I * (Real.sqrt 3 : ℂ))

example : hk_kappa 0 0 = 0 := by simp [hk_kappa]

lemma hk_B_E' (a b : Fin 2) (u w : Fin 3 ⊕ Fin 3) :
    b60_E.baseChange ℂ (hk_B (a, u)) (hk_B (b, w)) =
      if u = w then hk_epsd u * hk_kappa a b else 0 := hk_B_E (a, u) (b, w)

lemma hk_G_B_E (Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (b b' : Fin 2)
    (v w : Fin 3 ⊕ Fin 3) :
    b60_E.baseChange ℂ (hk_G Γ (hk_B (b, v))) (hk_G Γ (hk_B (b', w))) =
      (∑ u, hk_coef Γ b u v * hk_coef Γ b' u w * hk_epsd u) * hk_kappa b b' := by
  rw [hk_G_B, hk_G_B]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hk_B_E',
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

lemma hk_G_E {Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ}
    (hΓ : Γᴴ * hk_eps * Γ = hk_eps) (x y : ℂ ⊗[ℤ] b60_Lattice) :
    b60_E.baseChange ℂ (hk_G Γ x) (hk_G Γ y) = b60_E.baseChange ℂ x y := by
  have key : (b60_E.baseChange ℂ).compl₁₂ (hk_G Γ) (hk_G Γ) = b60_E.baseChange ℂ := by
    refine LinearMap.ext_basis hk_B hk_B fun ⟨b, v⟩ ⟨b', w⟩ => ?_
    rw [LinearMap.compl₁₂_apply, hk_G_B_E, hk_B_E']
    have h := hk_Gamma_entries hΓ
    fin_cases b <;> fin_cases b'
    · simp [hk_kappa]
    · have h' := h w v
      have e : ∑ u, hk_coef Γ 0 u v * hk_coef Γ 1 u w * hk_epsd u =
          ∑ u, starRingEnd ℂ (Γ u w) * hk_epsd u * Γ u v := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [hk_coef, Fin.isValue, ↓reduceIte, one_ne_zero]
        ring
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      rw [e, h']
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw, Ne.symm hvw]
    · have h' := h v w
      have e : ∑ u, hk_coef Γ 1 u v * hk_coef Γ 0 u w * hk_epsd u =
          ∑ u, starRingEnd ℂ (Γ u v) * hk_epsd u * Γ u w := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [hk_coef, Fin.isValue, ↓reduceIte, one_ne_zero]
        ring
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      rw [e, h']
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw]
    · simp [hk_kappa]
  exact LinearMap.congr_fun₂ key x y

lemma hk_G_omega (Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (x : ℂ ⊗[ℤ] b60_Lattice) :
    hk_G Γ (b60_omegaC x) = b60_omegaC (hk_G Γ x) := by
  have key : hk_G Γ ∘ₗ b60_omegaC = b60_omegaC ∘ₗ hk_G Γ := by
    refine hk_B.ext fun ⟨b, v⟩ => ?_
    simp only [LinearMap.comp_apply, hk_B_omega, map_smul, hk_G_B, map_sum, Finset.smul_sum,
      smul_smul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_comm]
  exact LinearMap.congr_fun key x

lemma hk_G_conj_B (Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (b : Fin 2)
    (v : Fin 3 ⊕ Fin 3) :
    b2_conj b60_Lattice (hk_G Γ (hk_B (b, v))) = hk_G Γ (hk_B (if b = 0 then 1 else 0, v)) := by
  rw [hk_G_B, hk_G_B, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [b2a_conj_smul, hk_B_conj]
  congr 1
  fin_cases b <;> simp [hk_coef]

lemma hk_G_conj (Γ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (x : ℂ ⊗[ℤ] b60_Lattice) :
    b2_conj b60_Lattice (hk_G Γ x) = hk_G Γ (b2_conj b60_Lattice x) := by
  conv_lhs => rw [← hk_B.sum_repr x]
  conv_rhs => rw [← hk_B.sum_repr x]
  simp only [map_sum, map_smul, b2a_conj_smul]
  refine Finset.sum_congr rfl fun ⟨b, v⟩ _ => ?_
  rw [hk_G_conj_B, hk_B_conj]

lemma hk_repr_conj (x : ℂ ⊗[ℤ] b60_Lattice) (p : hk_ι) :
    b60_basis.repr (b2_conj b60_Lattice x) p = starRingEnd ℂ (b60_basis.repr x p) := by
  conv_lhs => rw [← b60_basis.sum_repr x]
  simp only [map_sum, b2a_conj_smul, b60_conj_basis, map_smul, Module.Basis.repr_self,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma hk_toC_of_real (G : (ℂ ⊗[ℤ] b60_Lattice) →ₗ[ℂ] (ℂ ⊗[ℤ] b60_Lattice))
    (hG : ∀ x, b2_conj b60_Lattice (G x) = G (b2_conj b60_Lattice x)) :
    hk_toC (Matrix.of fun p q => (b60_basis.repr (G (b60_basis q)) p).re) = G := by
  refine b60_basis.ext fun q => ?_
  rw [hk_toC_basis]
  conv_rhs => rw [← b60_basis.sum_repr (G (b60_basis q))]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [Matrix.of_apply]
  apply Complex.conj_eq_iff_re.mp
  rw [← hk_repr_conj, hG, b60_conj_basis]

lemma hk_toC_injective : Function.Injective hk_toC := by
  intro g h hgh
  have := (Matrix.toLin b60_basis b60_basis).injective hgh
  exact Matrix.map_injective Complex.ofReal_injective this

lemma hk_toC_E_basis (g : Matrix hk_ι hk_ι ℝ) (p q : hk_ι) :
    b60_E.baseChange ℂ (hk_toC g (b60_basis p)) (hk_toC g (b60_basis q)) =
      (((gᵀ * hk_E.map (Int.cast : ℤ → ℝ) * g) p q : ℝ) : ℂ) := by
  rw [hk_toC_basis, hk_toC_basis]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hk_E_basis,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma hk_mem_group_of {g : Matrix hk_ι hk_ι ℝ}
    (hE : ∀ x y, b60_E.baseChange ℂ (hk_toC g x) (hk_toC g y) = b60_E.baseChange ℂ x y)
    (hω : ∀ x, hk_toC g (b60_omegaC x) = b60_omegaC (hk_toC g x)) : g ∈ hk_group ℝ := by
  refine ⟨?_, ?_⟩
  · show gᴴ * _ * g = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext p q
    apply Complex.ofReal_injective
    rw [← hk_toC_E_basis, hE, hk_E_basis]
    simp
  · apply hk_toC_injective
    rw [hk_toC_mul, hk_toC_mul, hk_toC_Omega]
    exact LinearMap.ext hω

lemma hk_fs_inl (k : Fin 3) : finSumFinEquiv (Sum.inl k : Fin 3 ⊕ Fin 3) = Fin.castAdd 3 k :=
  finSumFinEquiv_apply_left k

lemma hk_fs_inr (j : Fin 3) : finSumFinEquiv (Sum.inr j : Fin 3 ⊕ Fin 3) = j.addNat 3 := by
  rw [finSumFinEquiv_apply_right]
  exact Fin.ext (by simp)

lemma hk_frame_B_neg (z : Fin 9 → ℂ) (k : Fin 3) :
    b60_frame z (0, k) = hk_B (0, Sum.inl k) +
      ∑ j : Fin 3, g32m_toMat z j k • hk_B (0, Sum.inr j) := by
  simp [b60_frame, hk_B_apply, hk_fs_inl, hk_fs_inr]

lemma hk_frame_B_pos (z : Fin 9 → ℂ) (j : Fin 3) :
    b60_frame z (1, j) = hk_B (1, Sum.inr j) +
      ∑ k : Fin 3, g32m_toMat z j k • hk_B (1, Sum.inl k) := by
  simp [b60_frame, hk_B_apply, hk_fs_inl, hk_fs_inr]

lemma hk_G_frame_neg (A P S : Matrix (Fin 3) (Fin 3) ℂ) (z : Fin 9 → ℂ) (hz : g32m_toMat z = A)
    (i : Fin 3) :
    hk_G (Matrix.fromBlocks P (Aᴴ * S) (A * P) S) (hk_B (0, Sum.inl i)) =
      ∑ k, P k i • b60_frame z (0, k) := by
  rw [hk_G_B, Fintype.sum_sum_type]
  simp only [hk_frame_B_neg, hz, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
    hk_coef, ↓reduceIte, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply,
    Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

lemma hk_G_frame_pos (A P S : Matrix (Fin 3) (Fin 3) ℂ) (z : Fin 9 → ℂ) (hz : g32m_toMat z = A)
    (i : Fin 3) :
    hk_G (Matrix.fromBlocks P (Aᴴ * S) (A * P) S) (hk_B (1, Sum.inr i)) =
      ∑ j, starRingEnd ℂ (S j i) • b60_frame z (1, j) := by
  rw [hk_G_B, Fintype.sum_sum_type]
  simp only [hk_frame_B_pos, hz, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
    hk_coef, one_ne_zero, ↓reduceIte, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
    Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, RCLike.star_def,
    Complex.conj_conj, Finset.sum_smul]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

lemma hk_finrank_F (z : Fin 9 → ℂ) : Module.finrank ℂ ↥(b60_F z) = 6 := by
  rw [b60_F, finrank_span_eq_card (b60_frame_independent z)]
  rfl

open scoped ComplexOrder in
theorem hk_from_origin (σ : g32m_Domain) :
    ∃ g ∈ hk_group ℝ, b60_F σ = (b60_F 0).map (hk_toC g) := by
  set A := g32m_toMat σ with hAdef
  have hA : (1 - Aᴴ * A).PosDef := by
    have hz : (σ : Fin 9 → ℂ) ∈ (g32m_Domain : Set (Fin 9 → ℂ)) := σ.2
    rw [g32m_domain_coe] at hz
    exact hz
  obtain ⟨P, hP⟩ := hk_exists_normalizer hA
  obtain ⟨S, hS⟩ := hk_exists_normalizer (hk_one_sub_mul_conj_posDef hA)
  set Γ := Matrix.fromBlocks P (Aᴴ * S) (A * P) S
  have hΓ := hk_Gamma_unitary hP hS
  set g : Matrix hk_ι hk_ι ℝ :=
    Matrix.of fun p q => (b60_basis.repr (hk_G Γ (b60_basis q)) p).re
  have hgG : hk_toC g = hk_G Γ := hk_toC_of_real _ (hk_G_conj Γ)
  have hg : g ∈ hk_group ℝ := hk_mem_group_of
    (fun x y => by rw [hgG]; exact hk_G_E hΓ x y)
    (fun x => by rw [hgG]; exact hk_G_omega Γ x)
  refine ⟨g, hg, ?_⟩
  have hle : (b60_F 0).map (hk_toC g) ≤ b60_F σ := by
    rw [hgG, b60_F, Submodule.map_span_le]
    rintro _ ⟨⟨a, i⟩, rfl⟩
    fin_cases a
    · have e : b60_frame 0 (0, i) = hk_B (0, Sum.inl i) := by
        rw [hk_frame_B_neg]; simp [g32m_toMat]
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e, hk_G_frame_neg A P S σ rfl]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(0, k), rfl⟩)
    · have e : b60_frame 0 (1, i) = hk_B (1, Sum.inr i) := by
        rw [hk_frame_B_pos]; simp [g32m_toMat]
      simp only [Fin.mk_one, Fin.isValue]
      rw [e, hk_G_frame_pos A P S σ rfl]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(1, j), rfl⟩)
  obtain ⟨T, hT⟩ : ∃ T : (ℂ ⊗[ℤ] b60_Lattice) ≃ₗ[ℂ] (ℂ ⊗[ℤ] b60_Lattice),
      (T : _ →ₗ[ℂ] _) = hk_toC g := ⟨hk_toCEquiv hg, rfl⟩
  symm
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [← hT, LinearEquiv.finrank_map_eq, hk_finrank_F, hk_finrank_F]

lemma hk_group_inv {g : Matrix hk_ι hk_ι ℝ} (hg : g ∈ hk_group ℝ) : g⁻¹ ∈ hk_group ℝ := by
  have hu := hk_group_isUnit_det hg
  have h1 : ∀ x, hk_toC g (hk_toC g⁻¹ x) = x := fun x => by
    rw [← LinearMap.comp_apply, ← hk_toC_mul, Matrix.mul_nonsing_inv _ hu, hk_toC_one',
      LinearMap.id_apply]
  refine hk_mem_group_of (fun x y => ?_) (fun x => ?_)
  · rw [← hk_toC_E hg, h1, h1]
  · apply (hk_toCEquiv hg).injective
    rw [hk_toCEquiv_apply, hk_toCEquiv_apply, h1, hk_toC_omega hg, h1]

lemma hk_frame_neg_eq (z : Fin 9 → ℂ) (i : Fin 3) :
    b60_frame z (0, i) = b60c_eigenBasis (0, Fin.castAdd 3 i) +
      ∑ j : Fin 3, g32m_toMat z j i • b60c_eigenBasis (0, Fin.natAdd 3 j) := by
  simp [b60_frame]

lemma hk_frame_pos_eq (z : Fin 9 → ℂ) (i : Fin 3) :
    b60_frame z (1, i) = b60c_eigenBasis (1, Fin.natAdd 3 i) +
      ∑ j : Fin 3, g32m_toMat z i j • b60c_eigenBasis (1, Fin.castAdd 3 j) := by
  simp [b60_frame]

lemma hk_cast_ne_nat (i j : Fin 3) : Fin.castAdd 3 i ≠ Fin.natAdd 3 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma hk_repr_frame_neg_cast (z : Fin 9 → ℂ) (i k : Fin 3) :
    b60c_eigenBasis.repr (b60_frame z (0, i)) (0, Fin.castAdd 3 k) = if i = k then 1 else 0 := by
  rw [hk_frame_neg_eq]
  simp only [map_add, map_sum, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    Prod.mk.injEq, true_and, (hk_cast_ne_nat _ _).symm, ite_false, smul_zero,
    Finset.sum_const_zero, add_zero, (Fin.castAdd_injective 3 3).eq_iff]

lemma hk_repr_frame_neg_nat (z : Fin 9 → ℂ) (i j : Fin 3) :
    b60c_eigenBasis.repr (b60_frame z (0, i)) (0, Fin.natAdd 3 j) = g32m_toMat z j i := by
  rw [hk_frame_neg_eq]
  simp only [map_add, map_sum, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    Prod.mk.injEq, true_and, hk_cast_ne_nat, ite_false, zero_add,
    (Fin.natAdd_injective 3 3).eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma hk_repr_frame_pos (z : Fin 9 → ℂ) (i : Fin 3) (m : Fin 6) :
    b60c_eigenBasis.repr (b60_frame z (1, i)) (0, m) = 0 := by
  rw [hk_frame_pos_eq]
  simp only [map_add, map_sum, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    Prod.mk.injEq]
  simp

lemma hk_repr_comb (w : Fin 9 → ℂ) (c : Fin 2 × Fin 3 → ℂ) (m : Fin 6) :
    b60c_eigenBasis.repr (∑ p, c p • b60_frame w p) (0, m) =
      ∑ i, c (0, i) * b60c_eigenBasis.repr (b60_frame w (0, i)) (0, m) := by
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [hk_repr_frame_pos, mul_zero, Finset.sum_const_zero, add_zero]

lemma hk_repr_comb_cast (w : Fin 9 → ℂ) (c : Fin 2 × Fin 3 → ℂ) (k : Fin 3) :
    b60c_eigenBasis.repr (∑ p, c p • b60_frame w p) (0, Fin.castAdd 3 k) = c (0, k) := by
  rw [hk_repr_comb]
  simp only [hk_repr_frame_neg_cast, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

lemma hk_repr_comb_nat (w : Fin 9 → ℂ) (c : Fin 2 × Fin 3 → ℂ) (j : Fin 3) :
    b60c_eigenBasis.repr (∑ p, c p • b60_frame w p) (0, Fin.natAdd 3 j) =
      ∑ i, g32m_toMat w j i * c (0, i) := by
  rw [hk_repr_comb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hk_repr_frame_neg_nat, mul_comm]

lemma hk_repr_comb_zero (w : Fin 9 → ℂ) (c : Fin 2 × Fin 3 → ℂ) (hc : ∀ i, c (0, i) = 0)
    (m : Fin 6) : b60c_eigenBasis.repr (∑ p, c p • b60_frame w p) (0, m) = 0 := by
  rw [hk_repr_comb]
  simp only [hc, zero_mul, Finset.sum_const_zero]

/-- Leading eigen-coordinates of the moved negative frame: `P k i` is the `k`-th coordinate of
`g · f_i` along `b60_eigen (-1) k`, with `f_i = b60_frame τ (0, i)`.
Source: van Geemen, LNM 1594, §5.10 (graph coordinates of the negative plane). -/
def hk_P (τ : Fin 9 → ℂ) (g : Matrix hk_ι hk_ι ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun k i => b60c_eigenBasis.repr (hk_toC g (b60_frame τ (0, i))) (0, Fin.castAdd 3 k)

/-- Trailing eigen-coordinates of the moved negative frame.
Source: as for `hk_P`. -/
def hk_Q (τ : Fin 9 → ℂ) (g : Matrix hk_ι hk_ι ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j i => b60c_eigenBasis.repr (hk_toC g (b60_frame τ (0, i))) (0, Fin.natAdd 3 j)

example (τ : Fin 9 → ℂ) : hk_P τ 1 = 1 := by
  ext k i
  simp only [hk_P, Matrix.of_apply, hk_toC_one', LinearMap.id_apply, hk_repr_frame_neg_cast,
    Matrix.one_apply, eq_comm]

lemma hk_Q_eq {g : Matrix hk_ι hk_ι ℝ} {τ σ : g32m_Domain} (h : hk_moves g τ σ) :
    hk_Q τ g = g32m_toMat σ * hk_P τ g := by
  ext j i
  have hmem : hk_toC g (b60_frame τ (0, i)) ∈ b60_F σ := by
    rw [h]; exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨(0, i), rfl⟩)
  rw [b60_F, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  simp only [hk_Q, hk_P, Matrix.of_apply, Matrix.mul_apply, ← hc, hk_repr_comb_nat,
    hk_repr_comb_cast]

lemma hk_toC_neg_eigen {g : Matrix hk_ι hk_ι ℝ} (hg : g ∈ hk_group ℝ) (z : Fin 9 → ℂ)
    (v : Fin 3 → ℂ) :
    b60_omegaC (hk_toC g (∑ i, v i • b60_frame z (0, i))) =
      ((if (0 : Fin 2) = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) •
        hk_toC g (∑ i, v i • b60_frame z (0, i)) := by
  rw [← hk_toC_omega hg, ← map_smul]
  simp only [↓reduceIte]
  congr 1
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, b60_omegaC_frame]
  simp only [↓reduceIte]
  rw [smul_smul, smul_smul]
  congr 1
  ring

lemma hk_repr_toC (g : Matrix hk_ι hk_ι ℝ) (v : ℂ ⊗[ℤ] b60_Lattice) (m : Fin 2 × Fin 6) :
    b60c_eigenBasis.repr (hk_toC g v) m = ∑ p, ∑ q, ((g p q : ℝ) : ℂ) *
      (b60_basis.repr v q * b60c_eigenBasis.repr (b60_basis p) m) := by
  conv_lhs => rw [← b60_basis.sum_repr v]
  simp only [map_sum, map_smul, hk_toC_basis, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma hk_continuous_repr_toC (v : ℂ ⊗[ℤ] b60_Lattice) (m : Fin 2 × Fin 6) :
    Continuous fun g : Matrix hk_ι hk_ι ℝ => b60c_eigenBasis.repr (hk_toC g v) m := by
  simp only [hk_repr_toC]
  refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
  exact (Complex.continuous_ofReal.comp ((continuous_apply q).comp (continuous_apply p))).mul
    continuous_const

lemma hk_matrixCoordinates_toMat (z : Fin 9 → ℂ) : b60c_matrixCoordinates (g32m_toMat z) = z := by
  funext k
  simp [b60c_matrixCoordinates, g32m_toMat]

/-- Coefficients of a rational functional on `b60_Lattice` in the standard basis.
Source: Mathlib `Pi.single`, `Finset.univ_sum_single`; `b2b_dual`. -/
def hk_coeff : b2b_dual b60_Lattice ≃ₗ[ℚ] (hk_ι → ℚ) where
  toFun φ := fun p => φ (Pi.single p 1)
  invFun v :=
    { toFun := fun y => ∑ p, v p * (y p : ℚ)
      map_add' := by
        intro x y
        simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro n y
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, eq_intCast, Int.cast_id,
          zsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring }
  left_inv φ := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [pi_eq_sum_univ y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
    congr 2
    funext q
    simp [Pi.single_apply, eq_comm]
  right_inv v := by
    funext p
    simp [Pi.single_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

example : hk_coeff 0 = 0 := map_zero _

lemma hk_coeff_apply (φ : b2b_dual b60_Lattice) (p : hk_ι) :
    hk_coeff φ p = φ (Pi.single p 1) := rfl

/-- The rational matrix `g` acting on functionals by precomposition, in coefficients `v ↦ v ᵥ* g`.
Source: the contravariant marking `e = I_τ ∘ g⁻¹ ∘ I_σ⁻¹`; Mathlib `Matrix.vecMul_vecMul`. -/
def hk_dualEquiv {g : Matrix hk_ι hk_ι ℚ} (hg : IsUnit g.det) :
    b2b_dual b60_Lattice ≃ₗ[ℚ] b2b_dual b60_Lattice :=
  hk_coeff.trans ((
    { toFun := fun v => v ᵥ* g
      invFun := fun v => v ᵥ* g⁻¹
      left_inv := fun v => by
        simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hg, Matrix.vecMul_one]
      right_inv := fun v => by
        simp only [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hg, Matrix.vecMul_one]
      map_add' := fun v w => Matrix.add_vecMul g v w
      map_smul' := fun c v => Matrix.smul_vecMul c v g } : (hk_ι → ℚ) ≃ₗ[ℚ] (hk_ι → ℚ)).trans
    hk_coeff.symm)

example : hk_dualEquiv (g := 1) (by simp) 0 = 0 := map_zero _

lemma hk_coeff_dualEquiv {g : Matrix hk_ι hk_ι ℚ} (hg : IsUnit g.det)
    (φ : b2b_dual b60_Lattice) : hk_coeff (hk_dualEquiv hg φ) = hk_coeff φ ᵥ* g := by
  simp [hk_dualEquiv]

lemma hk_coeff_flat (u : b60_Lattice) (p : hk_ι) :
    hk_coeff (b2b_flat b60_Lattice b60_E ((1 : ℚ) ⊗ₜ u)) p = (b60_E u (Pi.single p 1) : ℚ) := by
  simp [hk_coeff_apply, b2b_flat]

lemma hk_coeff_flat_single (q p : hk_ι) :
    hk_coeff (b2b_flat b60_Lattice b60_E ((1 : ℚ) ⊗ₜ Pi.single q 1)) p = (hk_E q p : ℚ) := by
  rw [hk_coeff_flat]
  simp [hk_E, LinearMap.toMatrix₂'_apply]

lemma hk_coeff_dualAction (φ : b2b_dual b60_Lattice) :
    hk_coeff (b60_dualAction.1 φ) = hk_coeff φ ᵥ* hk_Omega.map (Int.cast : ℤ → ℚ) := by
  funext q
  rw [hk_coeff_apply]
  change φ (b60_omega (Pi.single q 1)) = _
  conv_lhs => rw [pi_eq_sum_univ (b60_omega (Pi.single q 1))]
  rw [map_sum]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hk_coeff_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]
  congr 1
  · congr 1
    funext r
    simp [Pi.single_apply, eq_comm]

lemma hk_musical_basis (q : hk_ι) :
    b2bpol_musical b60_Lattice b60_E (b60_basis q) =
      (1 : ℂ) ⊗ₜ b2b_flat b60_Lattice b60_E ((1 : ℚ) ⊗ₜ Pi.single q 1) := by
  rw [b60_basis, Module.Basis.baseChange_apply, Pi.basisFun_apply, b2bpol_musical_tmul]

lemma hk_dual_flat {g : Matrix hk_ι hk_ι ℚ} (hg : g ∈ hk_group ℚ) (hdet : IsUnit g.det)
    (q : hk_ι) :
    hk_dualEquiv hdet (∑ p, g p q • b2b_flat b60_Lattice b60_E ((1 : ℚ) ⊗ₜ Pi.single p 1)) =
      b2b_flat b60_Lattice b60_E ((1 : ℚ) ⊗ₜ Pi.single q 1) := by
  have h1 : gᴴ * _ * g = _ := hg.1
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  apply hk_coeff.injective
  rw [hk_coeff_dualEquiv]
  funext s
  rw [hk_coeff_flat_single]
  have := congrArg (fun M : Matrix hk_ι hk_ι ℚ => M q s) h1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at this
  rw [← this]
  simp only [Matrix.vecMul, dotProduct, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    hk_coeff_flat_single, smul_eq_mul, Finset.sum_mul]

lemma hk_musical_toC {g : Matrix hk_ι hk_ι ℚ} (hg : g ∈ hk_group ℚ) (hdet : IsUnit g.det)
    (v : ℂ ⊗[ℤ] b60_Lattice) :
    (hk_dualEquiv hdet).toLinearMap.baseChange ℂ
      (b2bpol_musical b60_Lattice b60_E (hk_toC (hk_ratCast g) v)) =
      b2bpol_musical b60_Lattice b60_E v := by
  have key : (hk_dualEquiv hdet).toLinearMap.baseChange ℂ ∘ₗ
      b2bpol_musical b60_Lattice b60_E ∘ₗ hk_toC (hk_ratCast g) =
      b2bpol_musical b60_Lattice b60_E := by
    refine b60_basis.ext fun q => ?_
    have hc : ∀ p, (((hk_ratCast g p q : ℝ)) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ]
        b2b_flat b60_Lattice b60_E ((1 : ℚ) ⊗ₜ Pi.single p 1)) =
        (1 : ℂ) ⊗ₜ[ℚ] (g p q • b2b_flat b60_Lattice b60_E ((1 : ℚ) ⊗ₜ Pi.single p 1)) := by
      intro p
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
        Rat.smul_one_eq_cast]
      simp [hk_ratCast]
    have hm : b2bpol_musical b60_Lattice b60_E (hk_toC (hk_ratCast g) (b60_basis q)) =
        (1 : ℂ) ⊗ₜ[ℚ] (∑ p, g p q • b2b_flat b60_Lattice b60_E ((1 : ℚ) ⊗ₜ Pi.single p 1)) := by
      rw [hk_toC_basis, map_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, hk_musical_basis, hc]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hm, LinearMap.baseChange_tmul,
      LinearEquiv.coe_coe, hk_dual_flat hg hdet, hk_musical_basis]
  exact LinearMap.congr_fun key v

lemma hk_isUnit_det_rat {g : Matrix hk_ι hk_ι ℚ} (hg : g ∈ hk_group ℚ) : IsUnit g.det := by
  have h := hk_group_isUnit_det (hk_ratCast_mem_group hg)
  rw [hk_ratCast_eq, ← RingHom.map_det] at h
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  rw [h0, map_zero] at h
  exact not_isUnit_zero h

lemma hk_dualEquiv_action {g : Matrix hk_ι hk_ι ℚ} (hg : g ∈ hk_group ℚ) (hdet : IsUnit g.det)
    (u : b2b_dual b60_Lattice) :
    hk_dualEquiv hdet (b60_dualAction.1 u) = b60_dualAction.1 (hk_dualEquiv hdet u) := by
  apply hk_coeff.injective
  rw [hk_coeff_dualEquiv, hk_coeff_dualAction, hk_coeff_dualAction, hk_coeff_dualEquiv,
    Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hg.2]

lemma hk_baseChange_marking {g : Matrix hk_ι hk_ι ℚ} (hdet : IsUnit g.det) (τ σ : g32m_Domain)
    (m : ℂ ⊗[ℚ] b2b_dual b60_Lattice) :
    ((b60_cohomologyEquiv σ).symm.trans ((hk_dualEquiv hdet).trans
      (b60_cohomologyEquiv τ))).toLinearMap.baseChange ℂ
      ((LinearEquiv.baseChange ℚ ℂ _ _ (b60_cohomologyEquiv σ)) m) =
      (LinearEquiv.baseChange ℚ ℂ _ _ (b60_cohomologyEquiv τ))
        ((hk_dualEquiv hdet).toLinearMap.baseChange ℂ m) := by
  induction m using TensorProduct.inductionOn with
  | tmul c φ => simp [LinearEquiv.baseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

lemma hk_dualForm_dualEquiv {g : Matrix hk_ι hk_ι ℚ} (hg : g ∈ hk_group ℚ) (hdet : IsUnit g.det)
    (τ : g32m_Domain) (u v : b2b_dual b60_Lattice) :
    b2b_dualForm b60_Lattice b60_E (hk_dualEquiv hdet u) (hk_dualEquiv hdet v) =
      b2b_dualForm b60_Lattice b60_E u v := by
  have hflat := b60_flat_bijective τ
  have hmus := b2bpol_musical_bijective b60_Lattice b60_E hflat
  set T := hk_toCEquiv (hk_ratCast_mem_group hg)
  set D := (hk_dualEquiv hdet).toLinearMap.baseChange ℂ
  have hc : ∀ x y : b2b_dual b60_Lattice,
      ((b2b_dualForm b60_Lattice b60_E x y : ℚ) : ℂ) =
        (b2b_dualForm b60_Lattice b60_E).baseChange ℂ ((1 : ℂ) ⊗ₜ x) ((1 : ℂ) ⊗ₜ y) := by
    intro x y
    rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Rat.smul_one_eq_cast]
  obtain ⟨w, hw⟩ := hmus.2 ((1 : ℂ) ⊗ₜ u)
  obtain ⟨z, hz⟩ := hmus.2 ((1 : ℂ) ⊗ₜ v)
  have hDu : D ((1 : ℂ) ⊗ₜ u) = (1 : ℂ) ⊗ₜ hk_dualEquiv hdet u := by
    simp [D, LinearMap.baseChange_tmul]
  have hDv : D ((1 : ℂ) ⊗ₜ v) = (1 : ℂ) ⊗ₜ hk_dualEquiv hdet v := by
    simp [D, LinearMap.baseChange_tmul]
  have hTw : ∀ x, D (b2bpol_musical b60_Lattice b60_E x) =
      b2bpol_musical b60_Lattice b60_E (T.symm x) := by
    intro x
    conv_lhs => rw [← T.apply_symm_apply x]
    exact hk_musical_toC hg hdet (T.symm x)
  apply (Rat.cast_injective (α := ℂ))
  rw [hc, hc, ← hDu, ← hDv, ← hw, ← hz, hTw, hTw,
    b2bpol_dualForm_musical _ _ hflat, b2bpol_dualForm_musical _ _ hflat]
  conv_rhs => rw [← T.apply_symm_apply w, ← T.apply_symm_apply z]
  exact (hk_toC_E (hk_ratCast_mem_group hg) _ _).symm

end HodgeLean.Foundations.Program
