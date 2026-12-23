module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafCupDegree

@[expose] public section

/-! # Evaluation of actual singular tensor presheaf multiplication
-/
noncomputable section
open CategoryTheory TopologicalSpace
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- On a pure tensor the actual singular presheaf product is the existing Alexander--Whitney product. -/
theorem singularCochainPresheafProductOf_tmul (R : Type) [CommRing R] (Y : TopCat.{0})
    (U : (Opens Y)ᵒᵖ) {p q k : ℕ} (h : p + q = k)
    (a : AlgebraicTopology.Singular.OpenCochains R Y U p)
    (b : AlgebraicTopology.Singular.OpenCochains R Y U q) :
    (singularCochainPresheafProductOf R Y h).app U (a ⊗ₜ[ℤ] b) =
      singularCochainProductOf R ((Opens.toTopCat Y).obj U.unop) h a b := rfl

end HodgeLean.Foundations.Motives
