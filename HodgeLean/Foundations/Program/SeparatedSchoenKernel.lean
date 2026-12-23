module
-- shake: keep-all

public import HodgeLean.Foundations.Program.SeparatedSchoenKernelProofs

/-! # Algebraic classes from a separated Schoen kernel

Implication from an algebraic cross-product kernel and an algebraic supplier class with nonzero
complementary trace. The construction of these inputs from the cover and supplier lattice is not
proved in this file. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program.G34Native
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program

/-- Contract the separated kernel against the algebraic supplier class.
Source: Severn, Transfer Theorem v0.16, §3.3, Proposition 3.6 (Supply). -/
theorem cfd_le_algebraicSpan_of_separatedKernel
    (A B : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d c p q v : ℕ) (hd : TopologicalSpace.dim B.left = d)
    (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (hc : 2 * q + v = 2 * c) (hv : v + 2 * p = 2 * d)
    (L : Submodule ℂ (ℂ ⊗[ℚ] HQ A (2 * q)))
    (hdata : SignedSchoenContractionChecks.separatedKernelInput A B d c p q v I hc hv L) :
    L ≤ (algebraicCycleClassSpan A q).baseChange ℂ :=
  cfd_le_algebraicSpan_of_separatedKernel_aux A B d c p q v hd I hc hv L hdata

example
    (A B : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d c p q v : ℕ) (hd : TopologicalSpace.dim B.left = d)
    (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (hc : 2 * q + v = 2 * c) (hv : v + 2 * p = 2 * d)
    (L : Submodule ℂ (ℂ ⊗[ℚ] HQ A (2 * q)))
    (hdata : SignedSchoenContractionChecks.separatedKernelInput A B d c p q v I hc hv L) :
    L ≤ (algebraicCycleClassSpan A q).baseChange ℂ :=
  cfd_le_algebraicSpan_of_separatedKernel A B d c p q v hd I hc hv L hdata

end HodgeLean.Foundations.Program
