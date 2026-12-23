module

public import HodgeLean.Foundations.Program.G34Native.SaturatedFiltrationImage

@[expose] public section

/-! # Spectral filtration dimensions on a saturated primitive image -/
set_option maxHeartbeats 400000
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native
variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The saturated filtration eigenspace maps to the original operator image of the matching
ambient filtration eigenspace.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1; restriction of commuting operators. -/
theorem saturatedSpectral_map_eq (a j : Λ →+ Λ) (N : ℕ)
    (ha : ∀ x, a (a x) = N • a x) (hN : N ≠ 0)
    (hc : ∀ x, a (j x) = j (a x)) (F : Submodule ℂ (ℂ ⊗[ℤ] Λ))
    (haF : F ≤ F.comap (b2_cplxMap a)) (μ : ℂ) :
    ((F.comap (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom)) ⊓
      Module.End.eigenspace (b2_cplxMap (saturatedImageOperator a j N hc)) μ).map
      (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom) =
      (F ⊓ Module.End.eigenspace (b2_cplxMap j) μ).map (b2_cplxMap a) := by
  let p := b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom
  let r := b2_cplxMap (projectorLift a N ha)
  let J := b2_cplxMap j
  let JL := b2_cplxMap (saturatedImageOperator a j N hc)
  have hp : p ∘ₗ JL = J ∘ₗ p := by ext c x; rfl
  have hAJ : b2_cplxMap a ∘ₗ J = J ∘ₗ b2_cplxMap a := by
    apply LinearMap.ext
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp only [LinearMap.comp_apply, map_zero]
    | add u v hu hv => simp only [LinearMap.comp_apply, map_add] at hu hv ⊢; rw [hu, hv]
    | tmul c x =>
      change c ⊗ₜ[ℤ] a (j x) = c ⊗ₜ[ℤ] j (a x)
      rw [hc]
  have hi : Function.Injective p := b2a_cplxMap_subtype_injective (projectorLattice a N).toAddSubgroup
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hj : JL u = μ • u := Module.End.mem_eigenspace_iff.mp hu.2
    have hv : J (p u) = μ • p u := by
      rw [← LinearMap.comp_apply, ← hp, LinearMap.comp_apply, hj, map_smul]
    refine ⟨(N : ℂ)⁻¹ • p u, ⟨F.smul_mem _ hu.1, ?_⟩, ?_⟩
    · apply Module.End.mem_eigenspace_iff.mpr
      change J ((N : ℂ)⁻¹ • p u) = μ • ((N : ℂ)⁻¹ • p u)
      rw [map_smul, hv, smul_comm]
    · have he : b2_cplxMap a (p u) = (N : ℂ) • p u := by
        have he := congrArg p (projectorComplexLift_subtype a N ha u)
        rw [projectorComplexLift_compatible a N ha, map_smul] at he
        exact he
      rw [map_smul, he, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rintro ⟨u, hu, rfl⟩
    have hj : J u = μ • u := Module.End.mem_eigenspace_iff.mp hu.2
    refine ⟨r u, ⟨?_, ?_⟩, projectorComplexLift_compatible a N ha u⟩
    · change p (r u) ∈ F
      rw [projectorComplexLift_compatible a N ha]
      exact haF hu.1
    · apply Module.End.mem_eigenspace_iff.mpr
      apply hi
      change p (JL (r u)) = p (μ • r u)
      rw [← LinearMap.comp_apply, hp, LinearMap.comp_apply,
        projectorComplexLift_compatible a N ha, map_smul,
        projectorComplexLift_compatible a N ha]
      have he := congrArg (fun f : Module.End ℂ (ℂ ⊗[ℤ] Λ) ↦ f u) hAJ
      change b2_cplxMap a (J u) = J (b2_cplxMap a u) at he
      rw [← he, hj, map_smul]

/-- Saturation preserves each commuting operator's filtration eigenspace dimension.
Source: Birkenhake–Lange, §§5.3, 12.1; injectivity of the lattice inclusion after complexification. -/
theorem saturatedSpectral_finrank (a j : Λ →+ Λ) (N : ℕ)
    (ha : ∀ x, a (a x) = N • a x) (hN : N ≠ 0)
    (hc : ∀ x, a (j x) = j (a x)) (F : Submodule ℂ (ℂ ⊗[ℤ] Λ))
    (haF : F ≤ F.comap (b2_cplxMap a)) (μ : ℂ) :
    Module.finrank ℂ
      ↥(F.comap (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom) ⊓
        Module.End.eigenspace (b2_cplxMap (saturatedImageOperator a j N hc)) μ) =
      Module.finrank ℂ ((F ⊓ Module.End.eigenspace (b2_cplxMap j) μ).map (b2_cplxMap a)) := by
  have hi := b2a_cplxMap_subtype_injective (projectorLattice a N).toAddSubgroup
  have he := (Submodule.equivMapOfInjective
    (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom) hi
    (F.comap (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom) ⊓
      Module.End.eigenspace (b2_cplxMap (saturatedImageOperator a j N hc)) μ)).finrank_eq
  rw [saturatedSpectral_map_eq a j N ha hN hc F haF μ] at he
  exact he

#print axioms saturatedSpectral_map_eq
#print axioms saturatedSpectral_finrank
end HodgeLean.Foundations.Program.G34Native
