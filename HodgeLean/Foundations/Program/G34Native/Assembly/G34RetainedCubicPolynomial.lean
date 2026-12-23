module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicPolynomialProofs

/-! # G34 C1.3(a), A1 — retained cubic polynomial

Implication from the pointwise retained-line comparison to the fixed polynomial,
and from that polynomial to the uniform degree contract.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Curves.Picard.Families (Product)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "ComplexBase" =>
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)))

/-- The graph ideals on the retained open have the polynomial of the prescribed cubic
polarization. The pointwise comparison uses the very immersion selected by the retained frame.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source.
Falsifier: at twist two `retainedCubic_polynomial_two` gives `6^8`, and
`retainedCubic_polynomial_two_ne_first` rejects copying the first-twist value. -/
theorem retainedCubic_hasGeometricHilbertPolynomial
    {n : ℕ} (_hn : 3 ≤ n)
    {b : wtr_Domain 4} (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (_hcenter : (⟨b, (graphCubeFrameAt b).center_mem⟩ : (graphCubeFrameAt b).domain) ∈ W)
    (F : W → FramedPolarisedAbelianScheme 8 G34PaperModuliA2W.g34N n ℂ)
    (_hTheta : ∀ w, (F w).IsThetaAdapted G34PaperModuliA2W.g34Delta G34PaperModuliA2W.g34FrameIndex)
    (e : ∀ w : W, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hLine : ∀ w : W, Nonempty
      (((Scheme.Modules.pullback ((e w).hom.left ≫ retainedCubicImmersion w.val)).obj
        (ProjSpace.twistingSheaf ℂ (graphCubeFrameAt b).n)) ≅ (F w).pol)) :
    ∀ w : W, HasGeometricHilbertPolynomial
      (degreeProjectiveSpace (graphCubeFrameAt b).n) ComplexBase
      (projectiveDegreeTwist (graphCubeFrameAt b).n) retainedCubicPolynomial (retainedCubicIdeal w.val) :=
  G34RetainedCubicPolynomialProofs.retainedCubic_hasGeometricHilbertPolynomial_aux _hn W _hcenter F _hTheta e hLine

#print axioms retainedCubic_hasGeometricHilbertPolynomial

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
