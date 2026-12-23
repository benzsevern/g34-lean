module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorDefs
public import HodgeLean.Foundations.Library.Families.FLTComplexAdapters
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Defs
public import HodgeLean.Foundations.LefschetzOneOne.Sequence
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardDefs
public import HodgeLean.RealDefs.F1569
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Foundations.DualForm
public import HodgeLean.Adapters.AbelianHomPullbackDefs

/-! # The class of a polarisation and the class-level Rosati condition

Vocabulary for `WeilAnalyticGeneratorClassSteps`: the polarisation module of a polarised abelian
scheme as a `Line` (`polarisationLine`), its rational first Chern class in `HQ _ 2`
(`polarisationClass`, through `analytifiedPicardClass` and `rationalChernClass`), and the
class-level Rosati condition `ClassRosatiSkew X a`: the degree-one pull-back of `a` is skew for the
2-vector of that class (`IsRosatiSkew`), that is `a' = -a` for the Rosati involution of the
polarisation. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps

/-- The polarisation module of a polarised abelian scheme, as a line (it is invertible). Source: FLT
at 6e837e75, the field `pol_isInvertible` of `PolarisedAbelianScheme`; Stacks Project, Tag 01CR
(invertible modules are locally trivial; citation not checked against the text). -/
def polarisationLine {g d n : ℕ} {S : Type} [CommRing S] (X : PolarisedAbelianScheme g d n S) :
    Curves.Picard.LineBundles.Line X.A where
  module := X.pol
  trivial y := by
    obtain ⟨W, hy, ⟨e⟩⟩ := X.pol_isInvertible.exists_trivialization y
    exact ⟨W, hy, ⟨(Scheme.Modules.restrictFunctorIsoPullback W.ι).app _ ≪≫ e⟩⟩

/-- The rational first Chern class of the polarisation of a complex polarised abelian scheme.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), Theorem 11.32 (citation not
checked against the text), through `rationalChernClass` and `analytifiedPicardClass`. -/
def polarisationClass {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) : HQ (Over.mk X.f) 2 :=
  haveI := FLTComplexAdapters.isIntegral_left X
  haveI := FLTComplexAdapters.isProjective_hom X
  LefschetzOneOne.rationalChernClass (Over.mk X.f)
    (LefschetzOneOne.StageTwo.analytifiedPicardClass (Over.mk X.f) (polarisationLine X))

/-- The class-level Rosati condition: the degree-one pull-back of `a` is skew for the 2-vector of
the polarisation class.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §5.1 (Rosati involution;
citation not checked against the text); `IsRosatiSkew`. -/
def ClassRosatiSkew {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) : Prop :=
  letI := X.L.grpObjOverMk
  haveI := FLTComplexAdapters.isIntegral_left X
  haveI := FLTComplexAdapters.isProjective_hom X
  letI := (torusCohomology_cupProductOf (Over.mk X.f)).finite
  IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf (Over.mk X.f)) (polarisationClass X))
    (homPullback a 1)

end HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps
