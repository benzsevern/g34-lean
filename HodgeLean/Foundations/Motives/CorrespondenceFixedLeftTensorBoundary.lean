module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorBidegree

@[expose] public section

/-! # The actual tensor boundary against a fixed singular cycle
-/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open HodgeLean.Foundations.Singular
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual tensor boundary against an original positive-degree cycle is
the signed original second-factor boundary.
Source: Hatcher, Algebraic Topology, §3.2, boundary of cross products. -/
theorem tensorChainFixedLeft_boundary_cycle_succ (X Y : TopCat.{0}) (p q : ℕ)
    (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (v : (rationalChains Y).X (q + 1)) :
    ((rationalTensorChains X Y).d ((p + 1) + (q + 1)) ((p + 1) + q)).hom
        (tensorChainFixedLeft X Y (p + 1) (q + 1) c v) =
      ((-1 : ℤˣ) ^ (p + 1)) • tensorChainFixedLeft X Y (p + 1) q c
        (((rationalChains Y).d (q + 1) q).hom v) := by
  have h := tensorChainInclusion_boundary X Y (p + 1) (q + 1)
    ((p + 1) + (q + 1)) ((p + 1) + q) rfl
  rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
      (show (ComplexShape.down ℕ).Rel (p + 1) p by simp) (q + 1)
      ((p + 1) + q) (by dsimp; omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ (p + 1)
      (show (ComplexShape.down ℕ).Rel (q + 1) q by simp)
      ((p + 1) + q) rfl] at h
  have hv := congrArg (fun k => k.hom (c ⊗ₜ[ℚ] v)) h
  change ((rationalTensorChains X Y).d ((p + 1) + (q + 1)) ((p + 1) + q)).hom
      ((tensorChainInclusion X Y (p + 1) (q + 1) _ rfl).hom (c ⊗ₜ[ℚ] v)) =
    ((-1 : ℤˣ) ^ (p + 1)) •
      (tensorChainInclusion X Y (p + 1) q _ rfl).hom
        (c ⊗ₜ[ℚ] (((rationalChains Y).d (q + 1) q).hom v))
  simpa [hc] using hv

end HodgeLean.Foundations.Motives
