module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafComplexProduct
public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafCupEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafGlobalSection

@[expose] public section

/-! # The actual singular multiplication on global pure tensor sections
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual total multiplication evaluates to the original cup of global cochains. -/
theorem singularCochainPresheafComplexProduct_globalSection (R : Type) [CommRing R]
    (Y : TopCat.{0}) (p q : ℕ)
    (a : AlgebraicTopology.Singular.OpenCochains R Y (op ⊤) p)
    (b : AlgebraicTopology.Singular.OpenCochains R Y (op ⊤) q) :
    ((singularCochainPresheafComplexProduct R Y).f (p + q)).app (op ⊤)
      (additiveTensorPresheafGlobalSection Y
        (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)
        (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y) p q a b) =
      singularCochainProductOf R ((Opens.toTopCat Y).obj ⊤) rfl a b := by
  have h := NatTrans.congr_app
    (singularCochainComplexProductComponent_summand R Y p q (p + q) rfl) (op ⊤)
  exact ConcreteCategory.congr_hom h (a ⊗ₜ[ℤ] b)

end HodgeLean.Foundations.Motives
