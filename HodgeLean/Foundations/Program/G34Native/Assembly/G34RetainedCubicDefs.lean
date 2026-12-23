module

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodCubeOverlapDefs
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison
public import HodgeLean.Foundations.Library.Hilbert.GeometricFibrePolynomialDefs
public import HodgeLean.Foundations.Library.Hilbert.ComplexProjPresentationDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSections
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2WU0
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame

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

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The single Hilbert polynomial of the degree-eight graph fibres in the cubic polarization.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source. The cubic type is `G34PaperModuliA2W.g34Delta`. -/
def retainedCubicPolynomial : Polynomial ℚ :=
  Polynomial.C (3 ^ 8 : ℚ) * Polynomial.X ^ 8

/-- The immersion selected by the retained frame, in the polynomial Proj coordinates.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source. The point equations are those in `GraphCubeFrameData.chart`. -/
def retainedCubicImmersion {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) :
    (boundary_g34_universalFamily.univ w.val).X.left ⟶ (degreeProjectiveSpace (graphCubeFrameAt b).n).left :=
  ((graphCubeFrameAt b).chart.2.2 w).choose ≫ (ProjSpace.projectiveSpaceIso ℂ (graphCubeFrameAt b).n).hom

/-- The kernel ideal of the retained immersion transported to the product over the complex point.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source. The first projection identifies the product over this point with the absolute Proj. -/
def retainedCubicIdeal {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) :
    (Product (degreeProjectiveSpace (graphCubeFrameAt b).n) ComplexBase).IdealSheafData :=
  (retainedCubicImmersion w).ker.comap
    (pullback.fst (degreeProjectiveSpace (graphCubeFrameAt b).n).hom (ComplexBase).hom)

/-- Restrict degree forms to global sections of the actual twisted closed subscheme.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source. This is the degree-form section map followed by the restriction adjunction unit. -/
def retainedCubicRestriction {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) (d : ℕ) :=
  let p := (degreeProjectiveSpace (graphCubeFrameAt b).n).hom
  let M := projectiveDegreeTwist (graphCubeFrameAt b).n d
  let q := (pullbackPushforwardAdjunction (retainedCubicImmersion w).ker.subschemeι).unit.app M
  ((toOModulePresheafHom p q).app ⊤).comp (projectiveTwistSectionEquiv ℂ (graphCubeFrameAt b).n d).toLinearMap

#print axioms retainedCubicPolynomial
#print axioms retainedCubicImmersion
#print axioms retainedCubicIdeal
#print axioms retainedCubicRestriction

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
