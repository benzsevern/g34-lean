module
-- shake: keep-all

import HodgeLean.Foundations.Program.SeparatedSchoenKernel
import HodgeLean.Foundations.Program.G34Native.MarkedProp46Assembly

public import HodgeLean.Foundations.Program.G34Native.SignedSchoenContractionChecksProofs

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program HodgeLean.Papers
open HodgeLean.Foundations
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

attribute [local irreducible] markedPrintedGeometricPrymFamily GeometricPrymFamily.toPrymFamily

local notation "markedFamily" => markedPrintedGeometricPrymFamily.toPrymFamily

-- The same selected occurrence index determines the chart, character and embedding.
-- The geometry input supplies the separated Milne kernel and the Schoen class on
-- the same product; the callback for signed products can remain unused.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
    (r : ℕ) (S : (markedFamily).S → Fin (r + 1) → SupplierChartData PrintedReflectionGroup)
    (χ : ∀ s j, (S s j).H →* ℂˣ)
    (hker : ∀ s j, (χ s j).ker = (S s j).χ.ker)
    (B : (markedFamily).S → Over (Spec ↧ℂ))
    [bGrp : ∀ s, GrpObj (B s)] [bComm : ∀ s, IsCommMonObj (B s)]
    [bInt : ∀ s, IsIntegral (B s).left] [bSmooth : ∀ s, Smooth (B s).hom]
    [bProj : ∀ s, IsProjective (B s).hom]
    (d c p v : (markedFamily).S → ℕ)
    (hd : ∀ s, TopologicalSpace.dim (B s).left = d s)
    (I : ∀ s, HQ (B s) (2 * d s) ≃ₗ[ℚ] ℚ)
    (hc : ∀ s, 2 * 4 + v s = 2 * c s) (hv : ∀ s, v s + 2 * p s = 2 * d s)
    (hdata : ∀ s (e : ∀ j, cyc_Field (S s j).m →ₐ[ℚ] ℂ),
      (∀ j u, e j (SupplierDeterminant.supplier_fieldValue (S s j) u) = (χ s j u : ℂ)) →
      let P := (markedFamily).fiber s
      letI := (torusCohomology_cupProductOf P.X).finite
      SignedSchoenContractionChecks.separatedKernelInput P.X (B s) (d s) (c s) (p s) 4 (v s)
        (I s) (hc s) (hv s) (g32p_wedgeClasses P.X P.W.Vs 8)) :
    g34s_Prop46 markedFamily := by
  classical
  refine markedPrintedGeometricPrymFamily_prop46_of_signed_products
    (hmarkedContraction := fun s _ => ?_)
  have hline : let P := (markedFamily).fiber s
      letI := (torusCohomology_cupProductOf P.X).finite
      Nonempty (Subtype fun L : Submodule ℂ (ℂ ⊗[ℚ] HQ P.X (2 * 4)) =>
        L = g32p_wedgeClasses P.X P.W.Vs 8 ∧
        L ≤ (algebraicCycleClassSpan P.X 4).baseChange ℂ) := by
    let P := (markedFamily).fiber s
    letI := (torusCohomology_cupProductOf P.X).finite
    choose e he using fun j => supplier_embedding_of_chart_character (S s j) (χ s j) (hker s j)
    refine ⟨⟨g32p_wedgeClasses P.X P.W.Vs 8, rfl, ?_⟩⟩
    exact @cfd_le_algebraicSpan_of_separatedKernel P.X (B s)
      P.grp P.comm P.integral P.smooth P.projective
      (bGrp s) (bComm s) (bInt s) (bSmooth s) (bProj s)
      (d s) (c s) (p s) 4 (v s) (hd s) (I s) (hc s) (hv s)
      (g32p_wedgeClasses P.X P.W.Vs 8) (hdata s e he)
  obtain ⟨L, hL, hspan⟩ := hline
  subst L
  exact hspan

local notation "complement" Q:arg s:arg =>
  AbelianQuotient.Variety.X (orderedProductVariety (Q s))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Proposition 4.6 on the marked family from an independent separated kernel
on the product with the ordered complementary factors.
Source: G34 v1.5, Proposition 4.6, steps 2–3; Milne (1999), Theorem 3.2;
Schoen (1988), Corollary 3.1. -/
public theorem markedPrintedGeometricPrymFamily_prop46_of_separated_kernel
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
    g34s_Prop46 markedFamily :=
  markedPrintedGeometricPrymFamily_prop46_of_separated_kernel_aux r Q d c p v hd I hc hv hdata

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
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
    ∀ s, wtr_WeilAlg ((markedFamily).fiber s) :=
  g34s_fiber_alg markedFamily
    (markedPrintedGeometricPrymFamily_prop46_of_separated_kernel r Q d c p v hd I hc hv hdata)

#print axioms markedPrintedGeometricPrymFamily_prop46_of_separated_kernel

end HodgeLean.Foundations.Program.G34Native
