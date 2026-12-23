module

public import HodgeLean.Foundations.Program.G34Native.SignedSchoenContractionChecksDefs

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

attribute [local irreducible] markedPrintedGeometricPrymFamily GeometricPrymFamily.toPrymFamily

local notation "markedFamily" => markedPrintedGeometricPrymFamily.toPrymFamily

local notation "complement" Q:arg s:arg =>
  AbelianQuotient.Variety.X (orderedProductVariety (Q s))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem markedPrintedGeometricPrymFamily_prop46_of_separated_kernel_aux
    (r : ℕ)
    (Q : (markedFamily).S → Fin r → HodgeLean.Foundations.AbelianQuotient.Variety)
    (d c p v : (markedFamily).S → ℕ)
    (hd : ∀ s, TopologicalSpace.dim (complement Q s).left = d s)
    (I : ∀ s, HQ (complement Q s) (2 * d s) ≃ₗ[ℚ] ℚ)
    (hc : ∀ s, 2 * 4 + v s = 2 * c s)
    (hv : ∀ s, v s + 2 * p s = 2 * d s)
    (hdata : ∀ s,
      let P := (markedFamily).fiber s
      let B := orderedProductVariety (Q s)
      letI := (torusCohomology_cupProductOf P.X).finite
      @SignedSchoenContractionChecks.separatedKernelInput P.X B.X
        P.grp P.comm P.integral P.smooth P.projective
        B.group B.commutative B.integral B.smooth B.projective
        (d s) (c s) (p s) 4 (v s) (I s) (hc s) (hv s)
        (g32p_wedgeClasses P.X P.W.Vs 8)) :
    g34s_Prop46 markedFamily := by
  intro s
  refine g32h46_weilAlg_of_line_aux ((markedFamily).fiber s) 4
    (g34h_h10_eq_four markedFamily s).1 ?_
  let P := (markedFamily).fiber s
  let B := orderedProductVariety (Q s)
  letI := P.grp
  letI := P.comm
  letI := P.integral
  letI := P.smooth
  letI := P.projective
  letI := B.group
  letI := B.commutative
  letI := B.integral
  letI := B.smooth
  letI := B.projective
  have hcₛ := hc s
  have hvₛ := hv s
  have htotal : 2 * c s + 2 * p s = 2 * 4 + 2 * d s := by omega
  obtain ⟨z, y, hy, ha, hΓ⟩ := hdata s
  intro x hx
  have hmem := cfd_correspondence_span_complex P.X B.X (d s) (c s) (p s) 4
    (hd s) (I s) htotal
    ((HQ.castEquiv (P.X ⊗ B.X) hcₛ).toLinearMap.baseChange ℂ
      (cq8_crossC P.X B.X (2 * 4) (v s) x z))
    y (hΓ x hx) hy
  have heval := cfd_cross_cup_projection_complex P.X B.X (d s) (c s) (p s) 4 (v s)
    (hd s) (I s) hcₛ hvₛ htotal x z y
  let a := TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
    ((I s).toLinearMap.baseChange ℂ ((cupProductOf B.X).cupC hvₛ z y))
  have hscaled : a • x ∈ (algebraicCycleClassSpan P.X 4).baseChange ℂ :=
    (congrArg (fun w => w ∈ (algebraicCycleClassSpan P.X 4).baseChange ℂ) heval).mp hmem
  change a ≠ 0 at ha
  have hinv := Submodule.smul_mem _ a⁻¹ hscaled
  exact (congrArg (fun w => w ∈ (algebraicCycleClassSpan P.X 4).baseChange ℂ)
    (inv_smul_smul₀ ha x)).mp hinv

end HodgeLean.Foundations.Program.G34Native

#print axioms HodgeLean.Foundations.Program.G34Native.markedPrintedGeometricPrymFamily_prop46_of_separated_kernel_aux
