module

public import HodgeLean.Foundations.Library.Singular.TensorScalarCochain

@[expose] public section

/-! # Tensor scalar cochains under actual chain maps -/
noncomputable section
open CategoryTheory
open HodgeLean.Foundations.Singular
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Scalar cochains in a specified bidegree commute with chain maps on both factors. -/
theorem tensorScalarCochain_tensorHom
    {K K' L L' : ChainComplex (ModuleCat ℚ) ℕ} (f : K ⟶ K') (g : L ⟶ L')
    (p q : ℕ) (φ : Module.Dual ℚ (K'.X p)) (ψ : Module.Dual ℚ (L'.X q)) :
    (tensorScalarCochain K' L' p q φ ψ).comp
        ((HomologicalComplex.tensorHom f g).f (p + q)).hom =
      tensorScalarCochain K L p q (φ.comp (f.f p).hom) (ψ.comp (g.f q).hom) := by
  have h : (HomologicalComplex.tensorHom f g).f (p + q) ≫
      ModuleCat.ofHom (tensorScalarCochain K' L' p q φ ψ) =
      ModuleCat.ofHom
        (tensorScalarCochain K L p q (φ.comp (f.f p).hom) (ψ.comp (g.f q).hom)) := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro r s hrs
    rw [← Category.assoc, tensorDegreeInclusion_naturality, Category.assoc]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    by_cases he : r = p ∧ s = q
    · obtain ⟨hr, hs⟩ := he
      subst r
      subst s
      change tensorScalarCochain K' L' p q φ ψ
        ((HomologicalComplex.ιTensorObj K' L' p q (p + q) hrs).hom
          ((f.f p).hom a ⊗ₜ[ℚ] (g.f q).hom b)) =
        tensorScalarCochain K L p q (φ.comp (f.f p).hom) (ψ.comp (g.f q).hom)
          ((HomologicalComplex.ιTensorObj K L p q (p + q) hrs).hom (a ⊗ₜ[ℚ] b))
      rw [tensorScalarCochain_self, tensorScalarCochain_self]
      rfl
    · change tensorScalarCochain K' L' p q φ ψ
        ((HomologicalComplex.ιTensorObj K' L' r s (p + q) hrs).hom
          ((f.f r).hom a ⊗ₜ[ℚ] (g.f s).hom b)) =
        tensorScalarCochain K L p q (φ.comp (f.f p).hom) (ψ.comp (g.f q).hom)
          ((HomologicalComplex.ιTensorObj K L r s (p + q) hrs).hom (a ⊗ₜ[ℚ] b))
      rw [tensorScalarCochain_other K' L' p q r s hrs he,
        tensorScalarCochain_other K L p q r s hrs he]
  exact congrArg ModuleCat.Hom.hom h

end HodgeLean.Foundations.Motives
