module
-- shake: keep-all

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import HodgeLean.Foundations.Program.VariationHodgeDefs

@[expose] public section

noncomputable section
open CategoryTheory
open scoped Matrix TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

theorem based_inverse_action_of_flat_comparison_aux
    {B ι : Type*} [TopologicalSpace B] [Fintype ι] [DecidableEq ι]
    (L : d1_LocalSystem B) (M : FundamentalGroupoid B ⥤ ModuleCat ℂ)
    (b₀ : B) (A : FundamentalGroup B b₀ → Matrix ι ι ℂ)
    (m : (ι → ℂ) ≃ₗ[ℂ] M.obj (FundamentalGroupoid.mk b₀))
    (F : ∀ b : B, M.obj (FundamentalGroupoid.mk b) →ₗ[ℂ] L.cFiber b)
    (hflat : ∀ {b d : B} (p : Path.Homotopic.Quotient b d),
      (L.transport p).toLinearMap.baseChange ℂ ∘ₗ F b =
        F d ∘ₗ (M.map (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p)).hom)
    (hmodel : ∀ g : FundamentalGroup B b₀,
      (M.map (FundamentalGroup.toPath g)).hom ∘ₗ m.toLinearMap =
        m.toLinearMap ∘ₗ Matrix.toLin' (A g)) :
    ∀ g : FundamentalGroup B b₀,
      (L.transport (FundamentalGroup.toPath g)).toLinearMap.baseChange ℂ ∘ₗ
          (F b₀ ∘ₗ m.toLinearMap) =
        (F b₀ ∘ₗ m.toLinearMap) ∘ₗ Matrix.toLin' (A g) := by
  intro g
  rw [← LinearMap.comp_assoc, hflat (FundamentalGroup.toPath g),
    LinearMap.comp_assoc, hmodel g, ← LinearMap.comp_assoc]

#print axioms based_inverse_action_of_flat_comparison_aux

end HodgeLean.Foundations.Program.G34Native
