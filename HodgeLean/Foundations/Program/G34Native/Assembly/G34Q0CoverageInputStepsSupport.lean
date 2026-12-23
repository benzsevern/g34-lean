module

public import HodgeLean.Foundations.Program.TorusAlgebraizationB51Basic
public import HodgeLean.Foundations.AutomorphyLineBundleDefs

/-! # Support for (c2) of the L1.1(c) split: one change of cover coordinates

Private helpers for `hasCharacterFactorCoordinates_of_coverEquiv_aux` in
`G34Q0CoverageInputStepsProofs.lean`, which reaches them through `import all` (that module is at the
1500-line limit). For a lattice change `ψ` and a complex-linear cover change `A` with
`A ∘ lattice = lattice ∘ ψ`, the complexification of `ψ` commutes with conjugation, carries `F̄₁`
into `F̄₂` and the lift to `F̄₁` to the lift to `F̄₂`, so `b5_H` of the transported form at
`(A x, A y)` is `b5_H` of `Q` at `(x, y)`; holomorphic functions pull back along `A`. Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.2 and §2.1 (citation not checked
against the text).
-/

public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34Q0CoverageInputSteps

/-- Holomorphic functions pull back along a complex-linear equivalence of coordinate spaces. -/
private theorem holomorphicOn_comp_linearEquiv {n m : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin m → ℂ))
    {S : Set (Fin m → ℂ)} {T : Set (Fin n → ℂ)} (hBT : ∀ x : T, e x.val ∈ S) {g : S → ℂ}
    (hg : g ∈ AutomorphyLineBundle.holomorphicOn S) :
    (fun x : T ↦ g ⟨e x.val, hBT x⟩) ∈ AutomorphyLineBundle.holomorphicOn T := by
  obtain ⟨G, hG, hGg⟩ := hg
  exact ⟨G ∘ e, hG.comp (LinearMap.toContinuousLinearMap e.toLinearMap).differentiableOn
    (fun x hx ↦ hBT ⟨x, hx⟩), fun x ↦ hGg _⟩

section CoverEquiv

variable {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [AddCommGroup Λ₂] (ψ : Λ₁ ≃ₗ[ℤ] Λ₂)

/-- The complexified lattice change commutes with complex conjugation. -/
private theorem baseChange_b2_conj (w : ℂ ⊗[ℤ] Λ₁) :
    ψ.toLinearMap.baseChange ℂ (b2_conj Λ₁ w) = b2_conj Λ₂ (ψ.toLinearMap.baseChange ℂ w) := by
  induction w with
  | tmul c m => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The complexified lattice change carries the base change of `Q` to that of `Q₂`. -/
private theorem baseChange_form_of_coverEquiv {Q : LinearMap.BilinForm ℤ Λ₁}
    {Q₂ : LinearMap.BilinForm ℤ Λ₂} (hQ : ∀ m m', Q₂ (ψ m) (ψ m') = Q m m') (a b : ℂ ⊗[ℤ] Λ₁) :
    Q₂.baseChange ℂ (ψ.toLinearMap.baseChange ℂ a) (ψ.toLinearMap.baseChange ℂ b) =
      Q.baseChange ℂ a b := by
  induction a with
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | tmul c m =>
    induction b with
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | tmul c' m' => simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        LinearEquiv.coe_coe, hQ]

variable [Module.Finite ℤ Λ₁] [Module.Finite ℤ Λ₂] {F₁ : Submodule ℂ (ℂ ⊗[ℤ] Λ₁)}
  {F₂ : Submodule ℂ (ℂ ⊗[ℤ] Λ₂)} {A : b5_V Λ₁ F₁ ≃ₗ[ℂ] b5_V Λ₂ F₂}
  (hA : ∀ l, A (b5_lattice Λ₁ F₁ l) = b5_lattice Λ₂ F₂ (ψ l))
include hA

/-- In cover coordinates the complexified lattice change is `A`. -/
private theorem coord_mkQ_baseChange (w : ℂ ⊗[ℤ] Λ₁) :
    b2_coord _ (F₂.mkQ (ψ.toLinearMap.baseChange ℂ w)) = A (b2_coord _ (F₁.mkQ w)) := by
  induction w with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c m =>
    have h : ∀ {L₀ : Type} [AddCommGroup L₀] (x : L₀), c ⊗ₜ[ℤ] x = c • ((1 : ℂ) ⊗ₜ[ℤ] x) :=
      fun x ↦ by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, h, h, map_smul, map_smul, map_smul, map_smul, map_smul]
    exact congrArg (c • ·) (hA m).symm

/-- The complexified lattice change carries `F̄₁` into `F̄₂`. -/
private theorem baseChange_mem_conj {w : ℂ ⊗[ℤ] Λ₁} (hw : w ∈ b2_conjSubmodule Λ₁ F₁) :
    ψ.toLinearMap.baseChange ℂ w ∈ b2_conjSubmodule Λ₂ F₂ := by
  refine (Submodule.span_le (p := (b2_conjSubmodule Λ₂ F₂).comap
    (ψ.toLinearMap.baseChange ℂ))).mpr ?_ hw
  rintro _ ⟨f, hf, rfl⟩
  have h0 := coord_mkQ_baseChange ψ hA f
  rw [show F₁.mkQ f = 0 from (Submodule.Quotient.mk_eq_zero F₁).mpr hf, map_zero, map_zero,
    LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  exact Submodule.subset_span ⟨_, h0, (baseChange_b2_conj ψ f).symm⟩

/-- The lift to `F̄` commutes with the coordinate change. -/
private theorem b5_lift_coverEquiv (hF₁ : b2_IsWeightOne Λ₁ F₁) (hF₂ : b2_IsWeightOne Λ₂ F₂)
    (x : b5_V Λ₁ F₁) :
    b5_lift Λ₂ F₂ hF₂ (A x) = ψ.toLinearMap.baseChange ℂ (b5_lift Λ₁ F₁ hF₁ x) := by
  have hx : b2_coord _ (F₁.mkQ (b5_lift Λ₁ F₁ hF₁ x)) = x :=
    (congrArg (b2_coord _) (Submodule.mk_quotientEquivOfIsCompl_apply hF₁
      ((b2_coord _).symm x))).trans ((b2_coord _).apply_symm_apply x)
  have key : ∀ w ∈ b2_conjSubmodule Λ₂ F₂, b5_lift Λ₂ F₂ hF₂ (b2_coord _ (F₂.mkQ w)) = w :=
    fun w hw ↦ by
      simp only [b5_lift, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
        LinearEquiv.symm_apply_apply, Submodule.mkQ_apply]
      exact congrArg Subtype.val (Submodule.quotientEquivOfIsCompl_apply_mk_right hF₂ ⟨w, hw⟩)
  rw [← key _ (baseChange_mem_conj ψ hA (b5_lift_mem_conj Λ₁ F₁ hF₁ x)),
    coord_mkQ_baseChange ψ hA, hx]

/-- The Hermitian form of `Q` in the new cover coordinates is that of the transported form. -/
private theorem b5_H_coverEquiv (hF₁ : b2_IsWeightOne Λ₁ F₁) (hF₂ : b2_IsWeightOne Λ₂ F₂)
    {Q : LinearMap.BilinForm ℤ Λ₁} {Q₂ : LinearMap.BilinForm ℤ Λ₂}
    (hQ : ∀ m m', Q₂ (ψ m) (ψ m') = Q m m') (x y : b5_V Λ₁ F₁) :
    b5_H Λ₂ F₂ hF₂ Q₂ (A x) (A y) = b5_H Λ₁ F₁ hF₁ Q x y := by
  simp only [b5_H, b5_lift_coverEquiv ψ hA hF₁ hF₂, ← baseChange_b2_conj ψ,
    baseChange_form_of_coverEquiv ψ hQ]

end CoverEquiv

end HodgeLean.Foundations.Program.G34Native.G34Q0CoverageInputSteps
