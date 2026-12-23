module

public import HodgeLean.Papers.G34Boundary
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! # Linear and antilinear transport of a Hermitian Gram matrix -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix
namespace HodgeLean.Foundations.Program.G34Native
variable {K : Type*} [Field K] [StarRing K]
variable {V W I : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype I] [DecidableEq I]

/-- Pull a basis back along an antilinear equivalence. The basis vectors are the actual
inverse images, so the resulting Gram matrix is conjugated.
Source: Bourbaki, Algebra, Ch. II, §§1–2, semilinear change of basis. -/
def antiTransportBasis (b : Module.Basis I K V) (e : W ≃ₗ⋆[K] V) : Module.Basis I K W := by
  have hli : LinearIndependent K (fun i => e.symm (b i)) :=
    b.linearIndependent.map_of_surjective_injectiveₛ (starRingEnd K)
      e.symm.toLinearMap.toAddMonoidHom (fun x => ⟨star x, star_star x⟩) e.symm.injective
      (fun r x => e.symm.map_smulₛₗ r x)
  have hsp : Submodule.span K (Set.range (fun i => e.symm (b i))) = ⊤ := by
    rw [show Set.range (fun i => e.symm (b i)) = e.symm '' Set.range b by
      exact Set.range_comp e.symm b]
    calc
      _ = (Submodule.span K (Set.range b)).map e.symm.toLinearMap :=
        (Submodule.map_span e.symm.toLinearMap (Set.range b)).symm
      _ = ⊤ := by
        rw [b.span_eq, Submodule.map_top]
        exact LinearMap.range_eq_top.mpr e.symm.surjective
  exact Module.Basis.mk hli (by rw [hsp])

/-- The transported vectors retain their specified inverse images.
Source: the construction `antiTransportBasis`. -/
theorem antiTransportBasis_apply (b : Module.Basis I K V) (e : W ≃ₗ⋆[K] V) (i : I) :
    antiTransportBasis b e i = e.symm (b i) := by
  unfold antiTransportBasis
  exact Module.Basis.mk_apply _ _ i

/-- A linear similarity pulls the reference basis back with the same rational or field scale.
Source: Bourbaki, Algebra, Ch. IX, §1, matrix of a sesquilinear form under a basis change. -/
theorem gram_transport_linear
    (H : W →ₗ⋆[K] W →ₗ[K] K) (B : V →ₗ⋆[K] V →ₗ[K] K)
    (b : Module.Basis I K V) (e : W ≃ₗ[K] V) (c : K)
    (he : ∀ x y, H x y = c * B (e x) (e y)) :
    LinearMap.toMatrix₂ (b.map e.symm) (b.map e.symm) H =
      c • LinearMap.toMatrix₂ b b B := by
  apply Matrix.ext
  intro i j
  simp only [LinearMap.toMatrix₂_apply, Module.Basis.map_apply,
    Matrix.smul_apply, smul_eq_mul, he, LinearEquiv.apply_symm_apply]

/-- An antilinear similarity conjugates the reference Gram matrix with the same scale.
Source: Bourbaki, Algebra, Ch. IX, §1; G34 v1.5, Proposition 7.1, conjugate alternative. -/
theorem gram_transport_antilinear
    (H : W →ₗ⋆[K] W →ₗ[K] K) (B : V →ₗ⋆[K] V →ₗ[K] K)
    (b : Module.Basis I K V) (e : W ≃ₗ⋆[K] V) (c : K)
    (he : ∀ x y, H x y = c * star (B (e x) (e y))) :
    LinearMap.toMatrix₂ (antiTransportBasis b e) (antiTransportBasis b e) H =
      c • (LinearMap.toMatrix₂ b b B).map star := by
  apply Matrix.ext
  intro i j
  simp only [LinearMap.toMatrix₂_apply, antiTransportBasis_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, he,
    LinearEquiv.apply_symm_apply]

#print axioms antiTransportBasis
#print axioms antiTransportBasis_apply
#print axioms gram_transport_linear
#print axioms gram_transport_antilinear
end HodgeLean.Foundations.Program.G34Native
