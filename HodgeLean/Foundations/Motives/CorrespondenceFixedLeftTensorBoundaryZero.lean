module

public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftTensorBoundary

@[expose] public section

/-! # Fixed-cycle tensor products on zero-dimensional input chains
-/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open HodgeLean.Foundations.Singular
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Crossing a positive-degree cycle with any zero-chain has zero boundary. -/
theorem tensorChainFixedLeft_boundary_zero (X Y : TopCat.{0}) (p : ℕ)
    (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (v : (rationalChains Y).X 0) :
    ((rationalTensorChains X Y).d ((p + 1) + 0) p).hom
      (tensorChainFixedLeft X Y (p + 1) 0 c v) = 0 := by
  have h := tensorChainInclusion_boundary X Y (p + 1) 0 ((p + 1) + 0) p rfl
  rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
      (show (ComplexShape.down ℕ).Rel (p + 1) p by simp) 0 p (by rfl),
    HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ (p + 1) 0 p (by simp)] at h
  have hv := congrArg (fun k => k.hom (c ⊗ₜ[ℚ] v)) h
  change ((rationalTensorChains X Y).d ((p + 1) + 0) p).hom
    ((tensorChainInclusion X Y (p + 1) 0 ((p + 1) + 0) rfl).hom (c ⊗ₜ[ℚ] v)) = 0
  simpa [hc] using hv

end HodgeLean.Foundations.Motives
