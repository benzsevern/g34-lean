module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.SignedSchoenContractionChecksDefs

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program.G34Native
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program

public theorem cfd_le_algebraicSpan_of_separatedKernel_aux
    (A B : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d c p q v : ℕ) (hd : TopologicalSpace.dim B.left = d)
    (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (hc : 2 * q + v = 2 * c) (hv : v + 2 * p = 2 * d)
    (L : Submodule ℂ (ℂ ⊗[ℚ] HQ A (2 * q)))
    (hdata : SignedSchoenContractionChecks.separatedKernelInput A B d c p q v I hc hv L) :
    L ≤ (algebraicCycleClassSpan A q).baseChange ℂ := by
  have htotal : 2 * c + 2 * p = 2 * q + 2 * d := by omega
  obtain ⟨z, y, hy, ha, hΓ⟩ := hdata
  intro x hx
  have hmem := cfd_correspondence_span_complex A B d c p q hd I htotal
    _ y (hΓ x hx) hy
  have heval := cfd_cross_cup_projection_complex A B d c p q v hd I hc hv htotal x z y
  let a := TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
    (I.toLinearMap.baseChange ℂ ((cupProductOf B).cupC hv z y))
  have hscaled : a • x ∈ (algebraicCycleClassSpan A q).baseChange ℂ :=
    (congrArg (fun w => w ∈ (algebraicCycleClassSpan A q).baseChange ℂ) heval).mp hmem
  change a ≠ 0 at ha
  have hinv := Submodule.smul_mem _ a⁻¹ hscaled
  exact (congrArg (fun w => w ∈ (algebraicCycleClassSpan A q).baseChange ℂ)
    (inv_smul_smul₀ ha x)).mp hinv

end HodgeLean.Foundations.Program
