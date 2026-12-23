module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductComparison
public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Relative

@[expose] public section

/-! # Original tensor bidegrees in the actual relative tensor quotient
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct

/-- Fix an original first-factor chain and insert the second chain in its
actual tensor bidegree.
Source: Hatcher, Algebraic Topology, §3.2, chain cross products. -/
def tensorChainFixedLeft (X Y : TopCat.{0}) (p q : ℕ)
    (c : (rationalChains X).X p) :
    (rationalChains Y).X q →ₗ[ℚ] (rationalTensorChains X Y).X (p + q) :=
  ((tensorChainInclusion X Y p q (p + q) rfl).hom).comp
    (TensorProduct.mk ℚ ((rationalChains X).X p) ((rationalChains Y).X q) c)

/-- Actual fixed-left tensor chains retain the original second-factor map.
Source: Hatcher, Algebraic Topology, §3.2, naturality of chain cross products. -/
theorem tensorChainFixedLeft_right_naturality (X : TopCat.{0})
    {Y Y' : TopCat.{0}} (f : Y ⟶ Y') (p q : ℕ)
    (c : (rationalChains X).X p) (v : (rationalChains Y).X q) :
    ((rationalTensorChainMap (𝟙 X) f).f (p + q)).hom
      (tensorChainFixedLeft X Y p q c v) =
    tensorChainFixedLeft X Y' p q c (((rationalChainMap f).f q).hom v) := by
  have h := tensorChainInclusion_naturality (𝟙 X) f p q (p + q) rfl
  have hid : rationalChainMap (𝟙 X) = 𝟙 (rationalChains X) := CategoryTheory.Functor.map_id _ _
  rw [hid] at h
  have hv := congrArg (fun k => k.hom (c ⊗ₜ[ℚ] v)) h
  change ((rationalTensorChainMap (𝟙 X) f).f (p + q)).hom
      ((tensorChainInclusion X Y p q (p + q) rfl).hom (c ⊗ₜ[ℚ] v)) =
    (tensorChainInclusion X Y' p q (p + q) rfl).hom
      (c ⊗ₜ[ℚ] (((rationalChainMap f).f q).hom v))
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    HomologicalComplex.id_f, ModuleCat.id_apply] using hv

end HodgeLean.Foundations.Motives
