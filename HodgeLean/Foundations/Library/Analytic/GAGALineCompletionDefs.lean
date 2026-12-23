module

public import HodgeLean.Foundations.Library.Analytic.GAGALineGlobalSections
public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifiedLine
public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalFrameStalk
public import HodgeLean.Ported.Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeLean.Ported.Hironaka.Algebra.SymmetricAlgebra.Away
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Coordinates for the projective completion of a line

The quotient projectivization uses the reciprocal line. The finite coordinate divides
the reciprocal-frame coordinate by the unit coordinate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne

namespace HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

variable {S : Scheme} {L : Line S}

/-- An affine refinement of one of the actual local frames used to construct the dual.
Source: Stacks Project (2026), §26.6 (Tag 01HX) and §17.25 (Tag 01CR). -/
structure AffineFrame (L : Line S) where
  center : S
  base : S.affineOpens
  subordinate : (base : S.Opens) ≤ L.frameCover.opens center

example (x : S) (U : S.affineOpens) (h : (U : S.Opens) ≤ L.frameCover.opens x) :
    (AffineFrame.mk x U h).base = U := rfl

/-- The module for the quotient convention on the projective completion.
Source: Stacks Project (2026), Definition 27.21.1 (Tag 01OB) and §27.6 (Tag 01M1). -/
abbrev splitModule (L : Line S) : S.Modules :=
  unit S ⊞ L.dual.module

example : splitModule L = (unit S ⊞ L.dual.module) := rfl

/-- The global projective bundle with its induced structure morphism to the complex field.
Source: Stacks Project (2026), Definition 27.21.1 (Tag 01OB). -/
abbrev completion (X : Over (Spec ↧ℂ)) (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    Over (Spec ↧ℂ) :=
  Over.mk ((splitModule L).projectiveBundleπ ≫ X.hom)

example (X : Over (Spec ↧ℂ)) (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    Scheme := (completion X L).left

/-- The bundle projection over the complex field.
Source: Stacks Project (2026), Definition 27.21.1 (Tag 01OB). -/
abbrev projection (X : Over (Spec ↧ℂ)) (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    completion X L ⟶ X :=
  Over.homMk (splitModule L).projectiveBundleπ rfl

example (X : Over (Spec ↧ℂ)) (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    completion X L ⟶ X := projection X L

/-- The unit-summand generator on an affine open.
Source: Stacks Project (2026), §27.21 (Tag 01OA), the quotient description. -/
def unitGenerator (L : Line S) (U : S.affineOpens) : Γ(splitModule L, U) :=
  (biprod.inl : unit S ⟶ splitModule L).val.app (op (U : S.Opens)) (1 : Γ(S, U))

example (U : S.affineOpens) : Γ(splitModule L, U) := unitGenerator L U

/-- The element of the reciprocal frame with coordinate one, included into the split module.
Source: Hartshorne, Algebraic Geometry (1977), II §5, dual frames. -/
def dualGenerator (i : AffineFrame L) : Γ(splitModule L, i.base) :=
  (biprod.inr : L.dual.module ⟶ splitModule L).val.app (op (i.base : S.Opens))
    (Matching.chartSection (c := L.frameCover.cocycle.dual) i.center i.subordinate 1)

example (i : AffineFrame L) : Γ(splitModule L, i.base) := dualGenerator i

/-- The affine piece of the Hironaka relative Proj over an affine open of the base.
Source: Stacks Project (2026), Definition 27.16.7 (Tag 01O0), relative Proj over affines. -/
abbrev projInclusion (L : Line S) [(splitModule L).IsQuasicoherent] (U : S.affineOpens) :
    affineProjectiveBundle Γ(S, U) Γ(splitModule L, U) ⟶ (splitModule L).projectiveBundle :=
  (projectiveBundleGluingData (splitModule L)).cover.f U

example [(splitModule L).IsQuasicoherent] (U : S.affineOpens) :
    IsOpenImmersion (projInclusion L U) :=
  (projectiveBundleGluingData (splitModule L)).cover.map_prop U

/-- The degree-zero localization at the homogeneous unit-summand generator.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7), standard opens of Proj. -/
abbrev finiteChartRing (L : Line S) (U : S.affineOpens) :=
  let R := Γ(S, U)
  let M := Γ(splitModule L, U)
  HomogeneousLocalization.Away (SymmetricAlgebra.grading R M)
    (SymmetricAlgebra.ι R M (unitGenerator L U))

example (U : S.affineOpens) : CommRing (finiteChartRing L U) := inferInstance

/-- The inclusion of the unit-summand basic open over an affine base open.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7), standard opens of Proj. -/
def finiteChartInclusion (L : Line S) [(splitModule L).IsQuasicoherent] (U : S.affineOpens) :
    Spec ↧(finiteChartRing L U) ⟶ (splitModule L).projectiveBundle :=
  let R := Γ(S, U)
  let M := Γ(splitModule L, U)
  Proj.awayι (SymmetricAlgebra.grading R M) _
    (SymmetricAlgebra.ι_mem_grading_one (unitGenerator L U)) one_pos ≫ projInclusion L U

/-- The unit basic open includes by an open immersion into the relative Proj.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7) and §27.16 (Tag 01NS). -/
instance finiteChartInclusion_isOpenImmersion (L : Line S)
    [(splitModule L).IsQuasicoherent] (U : S.affineOpens) :
    IsOpenImmersion (finiteChartInclusion L U) := by
  letI : IsOpenImmersion (projInclusion L U) :=
    (projectiveBundleGluingData (splitModule L)).cover.map_prop U
  unfold finiteChartInclusion
  infer_instance

example [(splitModule L).IsQuasicoherent] (U : S.affineOpens) :
    IsOpenImmersion (finiteChartInclusion L U) := finiteChartInclusion_isOpenImmersion L U

/-- The finite part of the affine piece as an open of the actual projective bundle.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7). -/
def finiteChartOpen (L : Line S) [(splitModule L).IsQuasicoherent] (U : S.affineOpens) :
    (splitModule L).projectiveBundle.Opens :=
  (finiteChartInclusion L U) ''ᵁ ⊤

example [(splitModule L).IsQuasicoherent] (U : S.affineOpens) :
    (splitModule L).projectiveBundle.Opens := finiteChartOpen L U

/-- The finite chart of the completion, obtained by uniting the unit-summand charts.
Source: Stacks Project (2026), §27.6 (Tag 01M1) and Definition 27.21.1 (Tag 01OB). -/
def finiteOpen (L : Line S) [(splitModule L).IsQuasicoherent] :
    (splitModule L).projectiveBundle.Opens :=
  ⨆ U : S.affineOpens, finiteChartOpen L U

example [(splitModule L).IsQuasicoherent] :
    IsOpen (↑(finiteOpen L) : Set (splitModule L).projectiveBundle) :=
  (finiteOpen L).isOpen

/-- The ratio of the reciprocal-frame generator and the unit-summand generator.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7), degree-zero localization. -/
def frameRatio (i : AffineFrame L) : finiteChartRing L i.base :=
  let R := Γ(S, i.base)
  let M := Γ(splitModule L, i.base)
  HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading R M)
    (SymmetricAlgebra.ι_mem_grading_one (unitGenerator L i.base)) 1
    (SymmetricAlgebra.ι R M (dualGenerator i))
    (by simpa only [one_nsmul] using SymmetricAlgebra.ι_mem_grading_one (dualGenerator i))

example (i : AffineFrame L) : finiteChartRing L i.base := frameRatio i

/-- The function (x_1/x_0) on the actual affine frame chart.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7). -/
def fibreCoordinate (i : AffineFrame L) [(splitModule L).IsQuasicoherent] :
    Γ((splitModule L).projectiveBundle, finiteChartOpen L i.base) :=
  ((finiteChartInclusion L i.base).appIso ⊤).inv
    ((Scheme.ΓSpecIso (CommRingCat.of (finiteChartRing L i.base))).inv (frameRatio i))

example (i : AffineFrame L) [(splitModule L).IsQuasicoherent] :
    Γ((splitModule L).projectiveBundle, finiteChartOpen L i.base) := fibreCoordinate i

/-- The polynomial chart map with its variable sent to the specified ratio.
Source: Stacks Project (2026), §27.13 (Tag 01ND), affine charts of projective space. -/
def chartPolynomialMap (i : AffineFrame L) :
    Polynomial Γ(S, i.base) →+* finiteChartRing L i.base :=
  Polynomial.eval₂RingHom (SymmetricAlgebra.toAway _) (frameRatio i)

example (i : AffineFrame L) : Polynomial Γ(S, i.base) →+* finiteChartRing L i.base :=
  chartPolynomialMap i

/-- The coefficient of a global algebraic section on a subordinate affine frame.
Source: Hartshorne, Algebraic Geometry (1977), II §5, locally free sheaves. -/
def algebraicCoefficient (i : AffineFrame L) (s : Γ(L.module, ⊤)) : Γ(S, i.base) :=
  L.frameCover.coordinate i.center i.base i.subordinate
    (L.module.presheaf.map (homOfLE (le_top : (i.base : S.Opens) ≤ ⊤)).op s)

example (i : AffineFrame L) (s : Γ(L.module, ⊤)) : Γ(S, i.base) := algebraicCoefficient i s

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The analytic inverse image of a Zariski open.
Source: Serre, GAGA (1956), §2, no. 7. -/
abbrev analyticOpen (X : Over (Spec ↧ℂ)) (U : X.left.Opens) : Opens (ComplexPoint X) :=
  (Opens.map (analyticToZariski X)).obj U

example (U : X.left.Opens) : Opens (ComplexPoint X) := analyticOpen X U

/-- The coefficient of an actual global analytic section in the pullback of the fixed frame.
Source: Serre, GAGA (1956), §2, no. 9, extension of scalars. -/
def analyticCoefficient {L : Line X.left} (i : AffineFrame L)
    (s : ((analytifyModules X).obj L.module).val.obj (op ⊤))
    (x : analyticOpen X i.base) : ℂ := by
  let U := L.frameCover.opens i.center
  let V := analyticOpen X i.base
  letI : (Over.post (X := U) (Opens.map (analyticToZariski X))).IsContinuous
      ((Opens.grothendieckTopology X.left).over U)
      ((Opens.grothendieckTopology (TopCat.of (ComplexPoint X))).over (analyticOpen X U)) :=
    StageTwo.AnalyticPullback.opensOverPostSiteContinuous (analyticToZariski X) U
  let e := StageTwo.AnalyticPullback.pullbackFrame (analyticToZariski X)
    (analytificationRingMap X) U (frameOver (L.trivial i.center).choose_spec.2.some)
  let c := localSheafFrameCoordinate e V
    ((Opens.map (analyticToZariski X)).map (homOfLE i.subordinate)).le
    (((analytifyModules X).obj L.module).val.map (homOfLE (le_top : V ≤ ⊤)).op s)
  exact (show (f4_analytification X).atlas.holSubring (V : Set (ComplexPoint X)) from c).val x

example {L : Line X.left} (i : AffineFrame L)
    (s : ((analytifyModules X).obj L.module).val.obj (op ⊤)) :
    analyticOpen X i.base → ℂ := analyticCoefficient i s

end HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteOpen
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.fibreCoordinate
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.analyticCoefficient
