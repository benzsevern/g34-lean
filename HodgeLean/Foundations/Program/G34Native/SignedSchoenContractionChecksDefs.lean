module

public import HodgeLean.Foundations.Program.SignedSchoenContraction
public import HodgeLean.Foundations.Program.G34Native.MarkedProp46Assembly
public import HodgeLean.Foundations.Library.Abelian.OrderedProductMilne

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

namespace SignedSchoenContractionChecks

/-- Separated cross-product kernel and its algebraic dual with a nonzero top trace.
Source: G34 v1.5, Proposition 4.6, steps 2–3; Fulton, Intersection Theory, §§8.1 and 16.1. -/
@[expose] public def separatedKernelInput
    (A B : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d c p q v : ℕ) (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (hc : 2 * q + v = 2 * c) (hv : v + 2 * p = 2 * d)
    (L : Submodule ℂ (ℂ ⊗[ℚ] HQ A (2 * q))) : Prop :=
  ∃ (z : ℂ ⊗[ℚ] HQ B v) (y : ℂ ⊗[ℚ] HQ B (2 * p)),
    y ∈ (algebraicCycleClassSpan B p).baseChange ℂ ∧
    TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
      (I.toLinearMap.baseChange ℂ ((cupProductOf B).cupC hv z y)) ≠ 0 ∧
    ∀ x ∈ L, (HQ.castEquiv (A ⊗ B) hc).toLinearMap.baseChange ℂ
      (cq8_crossC A B (2 * q) v x z) ∈ (algebraicCycleClassSpan (A ⊗ B) c).baseChange ℂ


/-- A zero top trace on every complementary pair precludes separated kernel data. -/
example
    (A B : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d c p q v : ℕ) (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (hc : 2 * q + v = 2 * c) (hv : v + 2 * p = 2 * d)
    (L : Submodule ℂ (ℂ ⊗[ℚ] HQ A (2 * q)))
    (hzero : ∀ (z : ℂ ⊗[ℚ] HQ B v) (y : ℂ ⊗[ℚ] HQ B (2 * p)),
      TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
        (I.toLinearMap.baseChange ℂ ((cupProductOf B).cupC hv z y)) = 0) :
    ¬ separatedKernelInput A B d c p q v I hc hv L := by
  rintro ⟨z, y, _, hpair, _⟩
  exact hpair (hzero z y)

end SignedSchoenContractionChecks

end HodgeLean.Foundations.Program.G34Native
