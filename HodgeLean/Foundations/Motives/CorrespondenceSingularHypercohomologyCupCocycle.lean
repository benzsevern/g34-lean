module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafSectionClassCongruence
public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafCocycleClass
public import HodgeLean.Foundations.Motives.CorrespondencePresheafHypercohomologyProductGlobalEdge
public import HodgeLean.Foundations.Motives.CorrespondenceSingularGlobalSectionProduct
public import HodgeLean.Foundations.Motives.CorrespondenceSingularResolutionTensorQuasiIso

@[expose] public section

/-! # The actual singular hypercohomology product on cocycles
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite
open AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual singular hypercohomology multiplication evaluates to the Alexander--Whitney cup cocycle. -/
theorem singularHypercohomologyProduct_cocycle (X : Over (Spec ↧ℂ))
    (R : Type) [Field R] [CharZero R]
    (A : NonnegativeInjectiveComplexResolution
      (AlgebraicTopology.Singular.singularCochainSheafComplex R (TopCat.of (ComplexPoint X))))
    (p q : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj ⊤)) p)
    (b : Cocycle R (TopCat.toSSet.obj ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj ⊤)) q) :
    letI := singularPresheafResolutionTensorComparison_quasiIso R (TopCat.of (ComplexPoint X)) A A
    presheafHypercohomologyProduct X A (singularCochainPresheafComplexProduct R _) p q
      (singularPresheafCocycleClass X R p a) (singularPresheafCocycleClass X R q b) =
    singularPresheafCocycleClass X R (p + q)
      (singularCupCocycle R ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj ⊤) p q a b) := by
  let Y := TopCat.of (ComplexPoint X)
  let K := AlgebraicTopology.Singular.singularCochainPresheafComplex R Y
  let μ := singularCochainPresheafComplexProduct R Y
  letI := singularPresheafResolutionTensorComparison_quasiIso R Y A A
  have ha : (K.d p (p + 1)).app (op ⊤) a.1 = 0 := by
    rw [AlgebraicTopology.Singular.singularCochainPresheafComplex_d]
    exact a.2
  have hb : (K.d q (q + 1)).app (op ⊤) b.1 = 0 := by
    rw [AlgebraicTopology.Singular.singularCochainPresheafComplex_d]
    exact b.2
  have hμ : (K.d (p + q) (p + q + 1)).app (op ⊤)
      ((μ.f (p + q)).app (op ⊤)
        (additiveTensorPresheafGlobalSection Y K K p q a.1 b.1)) = 0 := by
    rw [singularCochainPresheafComplexProduct_globalSection]
    rw [AlgebraicTopology.Singular.singularCochainPresheafComplex_d]
    exact (singularCupCocycle R ((Opens.toTopCat Y).obj ⊤) p q a b).2
  have h := presheafHypercohomologyProduct_globalEdge X A μ p q a.1 b.1 ha hb hμ
  have hcup : (K.d (p + q) (p + q + 1)).app (op ⊤)
      (singularCupCocycle R ((Opens.toTopCat Y).obj ⊤) p q a b).1 = 0 := by
    rw [AlgebraicTopology.Singular.singularCochainPresheafComplex_d]
    exact (singularCupCocycle R ((Opens.toTopCat Y).obj ⊤) p q a b).2
  exact h.trans (presheafSectionHypercohomologyClass_congr X K (p + q) _ _ hμ hcup
    (singularCochainPresheafComplexProduct_globalSection R Y p q a.1 b.1))

end HodgeLean.Foundations.Motives
