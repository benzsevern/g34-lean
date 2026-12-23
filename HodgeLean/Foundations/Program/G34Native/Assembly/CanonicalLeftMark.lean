module

public import HodgeLean.Foundations.Program.ParabolicCohomologyDefs

/-! # The left eigenspace mark determined by a rational `K`-marking

Let `V` be a rational vector space with an operator `J` and a `ℚ`-linear marking
`Φ : V ≃ₗ[ℚ] (ι → K)`, `K = ℚ(√-3)`, carrying `J` to multiplication by `ω = √-3`. Then the
`hp_embed ω`-eigenspace of `J ⊗ ℂ` on `ℂ ⊗ V` is identified with `ι → ℂ`: the inverse map is
`Φ ⊗ ℂ` followed by `hp_embed` in each coordinate (`eval`), and the map itself sends the
standard basis vector `eᵢ` to the eigenprojection of `1 ⊗ Φ⁻¹ eᵢ` (`incl`). Every rational
operator whose `Φ`-matrix is `A` acts on the eigenspace through `A.map hp_embed`
(`baseChange_comp_incl`).
Source: the decomposition `K ⊗_ℚ ℂ ≅ ℂ × ℂ` along the two embeddings of `K`, as in
van Geemen, LNM 1594, §5 (citation not checked against the text). -/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.CanonicalLeftMark

open HodgeLean.Foundations.Program

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The embedded generator `hp_embed √-3 = i√3`.
Source: `hp_embed`. -/
abbrev root : ℂ := hp_embed QuadraticAlgebra.omega

theorem omega_mul_omega : (QuadraticAlgebra.omega : hp_K) * QuadraticAlgebra.omega = -3 := by
  ext <;> simp <;> rfl

theorem root_mul_root : root * root = -3 := by
  rw [root, ← map_mul, omega_mul_omega, map_neg, map_ofNat]

theorem root_ne_zero : root ≠ 0 := by
  intro h
  have h3 := root_mul_root
  rw [h, zero_mul] at h3
  norm_num at h3

theorem hp_embed_eq (a : hp_K) : hp_embed a = (a.re : ℂ) + (a.im : ℂ) * root := by
  conv_lhs => rw [← QuadraticAlgebra.re_smul_add_im_smul a]
  rw [map_add, map_rat_smul, map_rat_smul, map_one, ← Rat.cast_smul_eq_qsmul ℂ,
    ← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul, smul_eq_mul, mul_one]

variable (Φ : V ≃ₗ[ℚ] (ι → hp_K))

/-- Coordinates of a rational vector after `hp_embed`.
Source: `hp_embed`. -/
def evalQ : V →ₗ[ℚ] (ι → ℂ) where
  toFun x i := hp_embed (Φ x i)
  map_add' x y := by
    funext i
    simp only [map_add, Pi.add_apply]
  map_smul' q x := by
    funext i
    simp only [map_smul, Pi.smul_apply, map_rat_smul, RingHom.id_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem evalQ_apply (x : V) (i : ι) : evalQ Φ x i = hp_embed (Φ x i) := rfl

/-- The complex coordinates `ℂ ⊗ V → (ι → ℂ)`, `z ⊗ x ↦ z • hp_embed ∘ Φ x`.
Source: `LinearMap.liftBaseChange`. -/
def eval : ℂ ⊗[ℚ] V →ₗ[ℂ] (ι → ℂ) := (evalQ Φ).liftBaseChange ℂ

omit [Fintype ι] [DecidableEq ι] in
theorem eval_tmul (z : ℂ) (x : V) : eval Φ (z ⊗ₜ x) = z • evalQ Φ x := rfl

variable (Jc : Module.End ℂ (ℂ ⊗[ℚ] V))

/-- The projector onto the `root`-eigenspace of an operator with square `-3`:
`(2 root)⁻¹ (Jc + root)`.
Source: the Lagrange interpolation polynomial of the two roots `± root`. -/
def proj : Module.End ℂ (ℂ ⊗[ℚ] V) := (2 * root)⁻¹ • (Jc + root • LinearMap.id)

theorem proj_apply (y : ℂ ⊗[ℚ] V) : proj Jc y = (2 * root)⁻¹ • (Jc y + root • y) := rfl

/-- The left mark: `eᵢ ↦ proj (1 ⊗ Φ⁻¹ eᵢ)`.
Source: `Fintype.linearCombination`. -/
def incl : (ι → ℂ) →ₗ[ℂ] ℂ ⊗[ℚ] V :=
  Fintype.linearCombination ℂ (fun i ↦ proj Jc (1 ⊗ₜ Φ.symm (Pi.single i 1)))

theorem incl_apply (v : ι → ℂ) :
    incl Φ Jc v = ∑ i, v i • proj Jc (1 ⊗ₜ Φ.symm (Pi.single i 1)) := rfl

variable (J : V →ₗ[ℚ] V)

section Laws

variable {Φ Jc J}
variable (hJ : ∀ x, Φ (J x) = (QuadraticAlgebra.omega : hp_K) • Φ x)
variable (hJc : Jc = J.baseChange ℂ)
include hJ hJc

omit [Fintype ι] [DecidableEq ι] hJc in
theorem J_J (x : V) : J (J x) = (-3 : ℚ) • x := by
  apply Φ.injective
  rw [hJ, hJ, smul_smul, omega_mul_omega, map_smul, ← Rat.cast_smul_eq_qsmul hp_K, Rat.cast_neg,
    Rat.cast_ofNat]

omit [Fintype ι] [DecidableEq ι] in
theorem Jc_Jc (y : ℂ ⊗[ℚ] V) : Jc (Jc y) = (-3 : ℂ) • y := by
  subst hJc
  induction y using TensorProduct.inductionOn with
  | tmul z x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, J_J hJ, TensorProduct.tmul_smul,
      ← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_neg, Rat.cast_ofNat]
  | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]

omit [Fintype ι] [DecidableEq ι] in
theorem Jc_proj (y : ℂ ⊗[ℚ] V) : Jc (proj Jc y) = root • proj Jc y := by
  rw [proj_apply, map_smul, map_add, map_smul, Jc_Jc hJ hJc, smul_comm root (2 * root)⁻¹]
  congr 1
  rw [smul_add, smul_smul, root_mul_root, add_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem proj_Jc (y : ℂ ⊗[ℚ] V) : proj Jc (Jc y) = root • proj Jc y := by
  rw [proj_apply, proj_apply, Jc_Jc hJ hJc, smul_comm root (2 * root)⁻¹]
  congr 1
  rw [smul_add, smul_smul, root_mul_root, add_comm]

omit [Fintype ι] [DecidableEq ι] hJ hJc in
theorem proj_of_mem {y : ℂ ⊗[ℚ] V} (hy : y ∈ Jc.eigenspace root) : proj Jc y = y := by
  rw [proj_apply, Module.End.mem_eigenspace_iff.mp hy, ← two_smul ℂ (root • y), smul_smul,
    smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero root_ne_zero), one_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem eval_Jc (y : ℂ ⊗[ℚ] V) : eval Φ (Jc y) = root • eval Φ y := by
  subst hJc
  induction y using TensorProduct.inductionOn with
  | tmul z x =>
    rw [LinearMap.baseChange_tmul, eval_tmul, eval_tmul, smul_comm root z]
    congr 1
    funext i
    simp only [Pi.smul_apply, evalQ_apply, hJ, smul_eq_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, smul_add]

omit [Fintype ι] [DecidableEq ι] in
theorem eval_proj (y : ℂ ⊗[ℚ] V) : eval Φ (proj Jc y) = eval Φ y := by
  rw [proj_apply, map_smul, map_add, map_smul, eval_Jc hJ hJc, ← two_smul ℂ (root • eval Φ y),
    smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero root_ne_zero),
    one_smul]

theorem eval_incl (v : ι → ℂ) : eval Φ (incl Φ Jc v) = v := by
  rw [incl_apply, map_sum]
  conv_rhs => rw [← Finset.univ_sum_single v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, eval_proj hJ hJc, eval_tmul, one_smul]
  funext k
  rw [Pi.smul_apply, evalQ_apply, LinearEquiv.apply_symm_apply, smul_eq_mul]
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same, Pi.single_eq_same, map_one, mul_one]
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, map_zero, mul_zero]

omit [Fintype ι] [DecidableEq ι] hJc in
theorem symm_smul (a : hp_K) (w : ι → hp_K) :
    Φ.symm (a • w) = a.re • Φ.symm w + a.im • J (Φ.symm w) := by
  apply Φ.injective
  rw [LinearEquiv.apply_symm_apply, map_add, map_smul, map_smul, hJ, LinearEquiv.apply_symm_apply]
  conv_lhs => rw [← QuadraticAlgebra.re_smul_add_im_smul a]
  rw [add_smul, smul_assoc, one_smul, smul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem proj_one_tmul_symm_smul (a : hp_K) (w : ι → hp_K) :
    proj Jc (1 ⊗ₜ Φ.symm (a • w)) = hp_embed a • proj Jc (1 ⊗ₜ Φ.symm w) := by
  have hJ1 : (1 : ℂ) ⊗ₜ[ℚ] J (Φ.symm w) = Jc (1 ⊗ₜ Φ.symm w) := by
    rw [hJc, LinearMap.baseChange_tmul]
  rw [symm_smul hJ, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    map_add, map_rat_smul, map_rat_smul, hJ1, proj_Jc hJ hJc, hp_embed_eq, add_smul, mul_smul,
    Rat.cast_smul_eq_qsmul ℂ, Rat.cast_smul_eq_qsmul ℂ]

omit hJ hJc in
theorem sum_smul_single (u : ι → hp_K) : ∑ i, u i • (Pi.single i 1 : ι → hp_K) = u := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem incl_eval (y : ℂ ⊗[ℚ] V) : incl Φ Jc (eval Φ y) = proj Jc y := by
  induction y using TensorProduct.inductionOn with
  | tmul z x =>
    have hzx : z ⊗ₜ[ℚ] x = z • ((1 : ℂ) ⊗ₜ[ℚ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [eval_tmul, map_smul, hzx, map_smul]
    congr 1
    rw [incl_apply]
    calc ∑ i, evalQ Φ x i • proj Jc (1 ⊗ₜ Φ.symm (Pi.single i 1))
        = ∑ i, proj Jc (1 ⊗ₜ Φ.symm (Φ x i • Pi.single i 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [proj_one_tmul_symm_smul hJ hJc, evalQ_apply]
      _ = proj Jc (1 ⊗ₜ Φ.symm (∑ i, Φ x i • Pi.single i 1)) := by
          rw [map_sum, TensorProduct.tmul_sum, map_sum]
      _ = proj Jc (1 ⊗ₜ x) := by
          rw [sum_smul_single, LinearEquiv.symm_apply_apply]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem incl_eq_proj (v : ι → ℂ) : incl Φ Jc v = proj Jc (incl Φ Jc v) := by
  conv_lhs => rw [← eval_incl hJ hJc v]
  exact incl_eval hJ hJc _

theorem incl_mem (v : ι → ℂ) : incl Φ Jc v ∈ Jc.eigenspace root := by
  rw [Module.End.mem_eigenspace_iff, incl_eq_proj hJ hJc v, Jc_proj hJ hJc]

omit hJ hJc in
/-- The left mark as a linear equivalence onto the `root`-eigenspace; its inverse is `eval`.
Source: `incl_mem`, `eval_incl`, `incl_eval` and `proj_of_mem`. -/
def leftMark (hJ : ∀ x, Φ (J x) = (QuadraticAlgebra.omega : hp_K) • Φ x)
    (hJc : Jc = J.baseChange ℂ) : (ι → ℂ) ≃ₗ[ℂ] Jc.eigenspace root :=
  { LinearMap.codRestrict (Jc.eigenspace root) (incl Φ Jc) (incl_mem hJ hJc) with
    invFun := fun y ↦ eval Φ y
    left_inv := fun v ↦ eval_incl hJ hJc v
    right_inv := fun y ↦ Subtype.ext ((incl_eval hJ hJc y.1).trans (proj_of_mem y.2)) }

omit hJ hJc in
theorem leftMark_apply (hJ : ∀ x, Φ (J x) = (QuadraticAlgebra.omega : hp_K) • Φ x)
    (hJc : Jc = J.baseChange ℂ) (v : ι → ℂ) :
    (leftMark hJ hJc v : ℂ ⊗[ℚ] V) = incl Φ Jc v := rfl

omit hJ hJc in
theorem leftMark_symm_apply (hJ : ∀ x, Φ (J x) = (QuadraticAlgebra.omega : hp_K) • Φ x)
    (hJc : Jc = J.baseChange ℂ) (y : Jc.eigenspace root) :
    (leftMark hJ hJc).symm y = eval Φ y := rfl

/-- A rational operator with `Φ`-matrix `A` acts on the left mark through `A.map hp_embed`.
Source: `incl_eval`, `incl_eq_proj` and `RingHom.map_mulVec`. -/
theorem baseChange_comp_incl (T : V →ₗ[ℚ] V) (A : Matrix ι ι hp_K)
    (hT : ∀ x, Φ (T x) = A.mulVec (Φ x)) :
    T.baseChange ℂ ∘ₗ incl Φ Jc = incl Φ Jc ∘ₗ Matrix.toLin' (A.map hp_embed) := by
  have hTJ (x : V) : T (J x) = J (T x) := by
    apply Φ.injective
    rw [hT, hJ, hJ, hT, Matrix.mulVec_smul]
  have hcomm (y : ℂ ⊗[ℚ] V) : T.baseChange ℂ (Jc y) = Jc (T.baseChange ℂ y) := by
    subst hJc
    induction y using TensorProduct.inductionOn with
    | tmul z x => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hTJ]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  have hproj (y : ℂ ⊗[ℚ] V) : T.baseChange ℂ (proj Jc y) = proj Jc (T.baseChange ℂ y) := by
    rw [proj_apply, proj_apply, map_smul, map_add, map_smul, hcomm]
  have heval (y : ℂ ⊗[ℚ] V) :
      eval Φ (T.baseChange ℂ y) = Matrix.toLin' (A.map hp_embed) (eval Φ y) := by
    induction y using TensorProduct.inductionOn with
    | tmul z x =>
      rw [LinearMap.baseChange_tmul, eval_tmul, eval_tmul, map_smul]
      congr 1
      funext i
      rw [evalQ_apply, hT, Matrix.toLin'_apply, RingHom.map_mulVec]
      rfl
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  calc T.baseChange ℂ (incl Φ Jc v) = T.baseChange ℂ (proj Jc (incl Φ Jc v)) := by
        rw [← incl_eq_proj hJ hJc v]
    _ = proj Jc (T.baseChange ℂ (incl Φ Jc v)) := hproj _
    _ = incl Φ Jc (eval Φ (T.baseChange ℂ (incl Φ Jc v))) := (incl_eval hJ hJc _).symm
    _ = incl Φ Jc (Matrix.toLin' (A.map hp_embed) v) := by rw [heval, eval_incl hJ hJc]

end Laws

/-! ### Examples on the model `V = Fin 2 → K`, `Φ = id`, `J = ω •` -/

local notation "modelΦ" => LinearEquiv.refl ℚ (Fin 2 → hp_K)
set_option quotPrecheck false in
local notation "modelJ" => (((QuadraticAlgebra.omega : hp_K) •
  (LinearMap.id : (Fin 2 → hp_K) →ₗ[hp_K] (Fin 2 → hp_K))).restrictScalars ℚ)

private theorem model_omega (x : Fin 2 → hp_K) :
    modelΦ (modelJ x) = (QuadraticAlgebra.omega : hp_K) • modelΦ x := rfl

example : root * root * (root * root) = 9 := by
  rw [root_mul_root]
  norm_num

example : evalQ modelΦ (fun _ ↦ QuadraticAlgebra.omega) 1 = root := rfl

example (z : ℂ) : eval modelΦ (z ⊗ₜ fun _ ↦ 1) 0 = z := by
  rw [eval_tmul, Pi.smul_apply, evalQ_apply, LinearEquiv.refl_apply, map_one, smul_eq_mul, mul_one]

example (y : ℂ ⊗[ℚ] (Fin 2 → hp_K)) :
    proj ((modelJ).baseChange ℂ) (proj ((modelJ).baseChange ℂ) y) = proj ((modelJ).baseChange ℂ) y :=
  proj_of_mem (Module.End.mem_eigenspace_iff.mpr
    (Jc_proj model_omega rfl y))

example : eval modelΦ (incl modelΦ ((modelJ).baseChange ℂ) (Pi.single 0 1)) 1 = 0 := by
  rw [eval_incl model_omega rfl, Pi.single_eq_of_ne (by decide)]

example : eval modelΦ (leftMark (Jc := (modelJ).baseChange ℂ)
    model_omega rfl (fun i ↦ (i : ℂ)) : ℂ ⊗[ℚ] (Fin 2 → hp_K)) 1 = 1 := by
  rw [leftMark_apply, eval_incl model_omega rfl]
  norm_num

end HodgeLean.Foundations.Program.G34Native.CanonicalLeftMark
