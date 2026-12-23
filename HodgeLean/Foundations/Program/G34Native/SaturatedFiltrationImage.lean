module

public import HodgeLean.Foundations.Program.G34Native.SaturatedProjectorHodge

@[expose] public section

/-! # The saturated filtration and the image of the original period projector -/
set_option maxHeartbeats 400000
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native
variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The ambient image of the saturated filtration equals the original operator image of the
filtration, retaining the specified nonzero normalization.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1. -/
theorem saturatedFiltration_map_eq (a : Λ →+ Λ) (N : ℕ)
    (ha : ∀ x, a (a x) = N • a x) (hN : N ≠ 0)
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (haF : F ≤ F.comap (b2_cplxMap a)) :
    (F.comap (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom)).map
      (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom) = F.map (b2_cplxMap a) := by
  let p := b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom
  let r := b2_cplxMap (projectorLift a N ha)
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(N : ℂ)⁻¹ • p u, F.smul_mem _ hu, ?_⟩
    have he : b2_cplxMap a (p u) = (N : ℂ) • p u := by
      have hc := congrArg p (projectorComplexLift_subtype a N ha u)
      rw [projectorComplexLift_compatible a N ha, map_smul] at hc
      exact hc
    rw [map_smul, he, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨r u, ?_, projectorComplexLift_compatible a N ha u⟩
    change p (r u) ∈ F
    rw [projectorComplexLift_compatible a N ha]
    exact haF hu

/-- Saturation preserves the dimension of the primitive filtration image.
Source: Birkenhake–Lange, §§5.3, 12.1; injectivity of complexification of the lattice inclusion. -/
theorem saturatedFiltration_finrank (a : Λ →+ Λ) (N : ℕ)
    (ha : ∀ x, a (a x) = N • a x) (hN : N ≠ 0)
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (haF : F ≤ F.comap (b2_cplxMap a)) :
    Module.finrank ℂ (F.comap (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom)) =
      Module.finrank ℂ (F.map (b2_cplxMap a)) := by
  have hi := b2a_cplxMap_subtype_injective (projectorLattice a N).toAddSubgroup
  have he := (Submodule.equivMapOfInjective
    (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom) hi
    (F.comap (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom))).finrank_eq
  rw [saturatedFiltration_map_eq a N ha hN F haF] at he
  exact he

#print axioms saturatedFiltration_map_eq
#print axioms saturatedFiltration_finrank
end HodgeLean.Foundations.Program.G34Native
