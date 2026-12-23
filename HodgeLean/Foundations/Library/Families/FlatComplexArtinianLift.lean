module

public import Mathlib

/-! # Exactness of a flat complex over an Artinian local ring from its residue field

Library step for the S1-C4a bridge B2: the `𝔪`-adic filtration argument for a three-term piece `C₀ → C₁ → C₂` of a
complex of modules over a ring `T`.

- `ker_lTensor_le_range_of_extension`: exactness after tensoring is closed under extensions of the coefficient module,
  when `C₂` is flat.
- `ker_lTensor_le_range_of_isTorsionBySet`: exactness after tensoring with any module killed by the maximal ideal,
  from exactness after base change to the residue field.
- `ker_lTensor_le_range_of_pow_smul_top_eq_bot`: the same for any module killed by a power of the maximal ideal.
- `ker_le_range_of_residueField`: over an Artinian local ring, with `C₂` flat, exactness after base change to the
  residue field gives exactness of `C₀ → C₁ → C₂` itself.
Claimed: these four statements. Not claimed: anything for rings that are not local, or for a non-flat `C₂`.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace HodgeLean.Foundations.Library.Families.FlatComplexArtinianLift

universe u

variable {T : Type u} [CommRing T]
variable {C₀ C₁ C₂ : Type u} [AddCommGroup C₀] [Module T C₀] [AddCommGroup C₁] [Module T C₁]
  [AddCommGroup C₂] [Module T C₂]

/-- Tensoring on the left and on the right commute. Source: Bourbaki, *Algebra I* (1974), Ch. II §3.2
(functoriality of the tensor product, citation not checked against the text). -/
theorem rTensor_lTensor_apply {Q Q'' N N' : Type u} [AddCommGroup Q] [Module T Q] [AddCommGroup Q'']
    [Module T Q''] [AddCommGroup N] [Module T N] [AddCommGroup N'] [Module T N']
    (ψ : Q →ₗ[T] Q'') (k : N →ₗ[T] N') (y : Q ⊗[T] N) :
    ψ.rTensor N' (k.lTensor Q y) = k.lTensor Q'' (ψ.rTensor N y) := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply]

/-- Exactness of `Q ⊗ C₀ → Q ⊗ C₁ → Q ⊗ C₂` is closed under extensions `0 → Q' → Q → Q'' → 0`, when `C₂` is flat.
Source: Weibel, *An Introduction to Homological Algebra* (1994), Thm. 1.3.1 (long exact sequence, exactness at the
middle term) and Prop. 3.2.4 (flat modules), citation not checked against the text. -/
theorem ker_lTensor_le_range_of_extension [Module.Flat T C₂]
    (f : C₀ →ₗ[T] C₁) (g : C₁ →ₗ[T] C₂) (hfg : g ∘ₗ f = 0)
    {Q' Q Q'' : Type u} [AddCommGroup Q'] [Module T Q'] [AddCommGroup Q] [Module T Q]
    [AddCommGroup Q''] [Module T Q''] (φ : Q' →ₗ[T] Q) (ψ : Q →ₗ[T] Q'')
    (hφ : Function.Injective φ) (hφψ : Function.Exact φ ψ) (hψ : Function.Surjective ψ)
    (h' : LinearMap.ker (g.lTensor Q') ≤ LinearMap.range (f.lTensor Q'))
    (h'' : LinearMap.ker (g.lTensor Q'') ≤ LinearMap.range (f.lTensor Q'')) :
    LinearMap.ker (g.lTensor Q) ≤ LinearMap.range (f.lTensor Q) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have h1 : g.lTensor Q'' (ψ.rTensor C₁ x) = 0 := by
    rw [← rTensor_lTensor_apply ψ g x, hx, map_zero]
  obtain ⟨w'', hw''⟩ := h'' (LinearMap.mem_ker.mpr h1)
  obtain ⟨w, rfl⟩ := LinearMap.rTensor_surjective C₀ hψ w''
  have h2 : ψ.rTensor C₁ (x - f.lTensor Q w) = 0 := by
    rw [map_sub, rTensor_lTensor_apply ψ f w, hw'', sub_self]
  obtain ⟨x', hx'⟩ := (rTensor_exact C₁ hφψ hψ (x - f.lTensor Q w)).mp h2
  have h3 : φ.rTensor C₂ (g.lTensor Q' x') = φ.rTensor C₂ 0 := by
    rw [rTensor_lTensor_apply φ g x', hx', map_sub, hx, ← LinearMap.comp_apply (g.lTensor Q),
      ← LinearMap.lTensor_comp, hfg, LinearMap.lTensor_zero, LinearMap.zero_apply, sub_zero, map_zero]
  have h4 : g.lTensor Q' x' = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := C₂) φ hφ h3
  obtain ⟨w', hw'⟩ := h' (LinearMap.mem_ker.mpr h4)
  refine ⟨w + φ.rTensor C₀ w', ?_⟩
  rw [map_add, ← rTensor_lTensor_apply φ f w', hw', hx']
  abel

/-- `cancelBaseChange` intertwines the base change of a linear map with tensoring by it. Source:
Bourbaki, *Algebra I* (1974), Ch. II §5.1 (extension of scalars, citation not checked against the
text). -/
theorem cancelBaseChange_lTensor_baseChange_apply {A : Type u} [CommRing A] [Algebra T A]
    {Q N N' : Type u} [AddCommGroup Q] [Module T Q] [Module A Q] [IsScalarTower T A Q]
    [AddCommGroup N] [Module T N] [AddCommGroup N'] [Module T N'] (k : N →ₗ[T] N')
    (y : Q ⊗[A] (A ⊗[T] N)) :
    AlgebraTensorModule.cancelBaseChange T A A Q N' ((k.baseChange A).lTensor Q y) =
      k.lTensor Q (AlgebraTensorModule.cancelBaseChange T A A Q N y) := by
  induction y using TensorProduct.inductionOn with
  | tmul q z =>
    induction z using TensorProduct.inductionOn with
    | tmul a c =>
      simp only [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul,
        AlgebraTensorModule.cancelBaseChange_tmul]
    | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Over a local ring, exactness of `C₀ → C₁ → C₂` after base change to the residue field gives exactness after
tensoring with any module killed by the maximal ideal (a vector space over the residue field).
Source: Bourbaki, *Algebra I* (1974), Ch. II §5.1 (extension of scalars) and Ch. II §3.7 (tensor products of free
modules are exact), citation not checked against the text. -/
theorem ker_lTensor_le_range_of_isTorsionBySet [IsLocalRing T]
    (f : C₀ →ₗ[T] C₁) (g : C₁ →ₗ[T] C₂) (hfg : g ∘ₗ f = 0)
    (hκ : LinearMap.ker (g.baseChange (IsLocalRing.ResidueField T)) ≤
      LinearMap.range (f.baseChange (IsLocalRing.ResidueField T)))
    (Q : Type u) [AddCommGroup Q] [Module T Q]
    (hQ : Module.IsTorsionBySet T Q (IsLocalRing.maximalIdeal T)) :
    LinearMap.ker (g.lTensor Q) ≤ LinearMap.range (f.lTensor Q) := by
  let _ : Module (IsLocalRing.ResidueField T) Q := hQ.module
  have : IsScalarTower T (IsLocalRing.ResidueField T) Q :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hexκ : Function.Exact (f.baseChange (IsLocalRing.ResidueField T))
      (g.baseChange (IsLocalRing.ResidueField T)) := by
    intro y
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := hκ (LinearMap.mem_ker.mpr hy)
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_zero,
        LinearMap.zero_apply]
  have hQex := Module.Flat.lTensor_exact Q hexκ
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hx' : (g.baseChange (IsLocalRing.ResidueField T)).lTensor Q
      ((AlgebraTensorModule.cancelBaseChange T (IsLocalRing.ResidueField T) (IsLocalRing.ResidueField T) Q
        C₁).symm x) = 0 := by
    apply (AlgebraTensorModule.cancelBaseChange T (IsLocalRing.ResidueField T) (IsLocalRing.ResidueField T) Q
      C₂).injective
    rw [cancelBaseChange_lTensor_baseChange_apply, LinearEquiv.apply_symm_apply, hx, map_zero]
  obtain ⟨w, hw⟩ := (hQex _).mp hx'
  refine ⟨AlgebraTensorModule.cancelBaseChange T (IsLocalRing.ResidueField T) (IsLocalRing.ResidueField T) Q C₀ w,
    ?_⟩
  rw [← cancelBaseChange_lTensor_baseChange_apply, hw, LinearEquiv.apply_symm_apply]

/-- Over a local ring with `C₂` flat, exactness of `C₀ → C₁ → C₂` after base change to the residue field gives
exactness after tensoring with any module killed by a power of the maximal ideal (induction on the power, through
the `𝔪`-adic filtration). Source: Hartshorne, *Algebraic Geometry* (1977), §III.12, proof of Thm. 12.11 (the
`𝔪`-adic filtration step, citation not checked against the text). -/
theorem ker_lTensor_le_range_of_pow_smul_top_eq_bot [IsLocalRing T] [Module.Flat T C₂]
    (f : C₀ →ₗ[T] C₁) (g : C₁ →ₗ[T] C₂) (hfg : g ∘ₗ f = 0)
    (hκ : LinearMap.ker (g.baseChange (IsLocalRing.ResidueField T)) ≤
      LinearMap.range (f.baseChange (IsLocalRing.ResidueField T)))
    (k : ℕ) :
    ∀ (Q : Type u) [AddCommGroup Q] [Module T Q],
      (IsLocalRing.maximalIdeal T) ^ k • (⊤ : Submodule T Q) = ⊥ →
        LinearMap.ker (g.lTensor Q) ≤ LinearMap.range (f.lTensor Q) := by
  induction k with
  | zero =>
    intro Q _ _ hQ
    have h0 : ∀ q : Q, q = 0 := by
      intro q
      have hq : q ∈ (IsLocalRing.maximalIdeal T) ^ 0 • (⊤ : Submodule T Q) := by
        rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        exact Submodule.mem_top
      rw [hQ] at hq
      exact (Submodule.mem_bot T).mp hq
    have hall : ∀ y : Q ⊗[T] C₁, y = 0 := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul q c => rw [h0 q, TensorProduct.zero_tmul]
      | add a b ha hb => rw [ha, hb, add_zero]
    intro x _
    rw [hall x]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro Q _ _ hQ
    let N : Submodule T Q := (IsLocalRing.maximalIdeal T) ^ k • ⊤
    have hN : Module.IsTorsionBySet T N (IsLocalRing.maximalIdeal T) := by
      intro x a
      rw [← Submodule.coe_eq_zero, Submodule.coe_smul]
      have hmem : (a : T) • (x : Q) ∈ (IsLocalRing.maximalIdeal T) ^ (k + 1) • (⊤ : Submodule T Q) := by
        rw [pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul a.2 x.2
      rw [hQ] at hmem
      exact (Submodule.mem_bot T).mp hmem
    have hQN : (IsLocalRing.maximalIdeal T) ^ k • (⊤ : Submodule T (Q ⧸ N)) = ⊥ := by
      rw [← Submodule.range_mkQ N, ← Submodule.map_top, ← Submodule.map_smul'']
      exact Submodule.mkQ_map_self N
    exact ker_lTensor_le_range_of_extension f g hfg N.subtype N.mkQ N.injective_subtype
      (LinearMap.exact_subtype_mkQ N) (Submodule.mkQ_surjective N)
      (ker_lTensor_le_range_of_isTorsionBySet f g hfg hκ N hN) (ih (Q ⧸ N) hQN)

/-- **Exactness from the residue field.** Over an Artinian local ring `T`, with `C₂` flat, exactness of
`C₀ → C₁ → C₂` after base change to the residue field gives exactness of `C₀ → C₁ → C₂` (the maximal ideal is
nilpotent, so `T` is killed by a power of it). Source: Hartshorne, *Algebraic Geometry* (1977), §III.12, proof of
Thm. 12.11 (the `𝔪`-adic filtration step, citation not checked against the text); Atiyah–Macdonald, *Introduction
to Commutative Algebra* (1969), Prop. 8.4 (the nilradical of an Artinian ring is nilpotent, citation not checked
against the text). -/
theorem ker_le_range_of_residueField [IsLocalRing T] [IsArtinianRing T] [Module.Flat T C₂]
    (f : C₀ →ₗ[T] C₁) (g : C₁ →ₗ[T] C₂) (hfg : g ∘ₗ f = 0)
    (hκ : LinearMap.ker (g.baseChange (IsLocalRing.ResidueField T)) ≤
      LinearMap.range (f.baseChange (IsLocalRing.ResidueField T))) :
    LinearMap.ker g ≤ LinearMap.range f := by
  obtain ⟨m, hm⟩ : IsNilpotent (IsLocalRing.maximalIdeal T) := by
    have h := IsArtinianRing.isNilpotent_jacobson T
    rwa [IsLocalRing.ringJacobson_eq_maximalIdeal] at h
  have hT : (IsLocalRing.maximalIdeal T) ^ m • (⊤ : Submodule T T) = ⊥ := by
    rw [hm, Ideal.zero_eq_bot]
    simp
  have hTex := ker_lTensor_le_range_of_pow_smul_top_eq_bot f g hfg hκ m T hT
  intro x hx
  have h1 : (1 : T) ⊗ₜ[T] x ∈ LinearMap.ker (g.lTensor T) := by
    rw [LinearMap.mem_ker, LinearMap.lTensor_tmul, LinearMap.mem_ker.mp hx, TensorProduct.tmul_zero]
  obtain ⟨w, hw⟩ := hTex h1
  have key : ∀ y : T ⊗[T] C₀, f (TensorProduct.lid T C₀ y) = TensorProduct.lid T C₁ (f.lTensor T y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul r c => simp only [TensorProduct.lid_tmul, LinearMap.lTensor_tmul, map_smul]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine ⟨TensorProduct.lid T C₀ w, ?_⟩
  rw [key, hw, TensorProduct.lid_tmul, one_smul]

end HodgeLean.Foundations.Library.Families.FlatComplexArtinianLift
