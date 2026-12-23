module

public import HodgeLean.Foundations.Library.BundleThom.Topology
public import HodgeLean.Foundations.Library.ChernWhitney.LineChernAnalytificationDefs
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonDefs
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.FrameCocycle
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ChartNormalRawBoundary
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicQuotientSection
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalChernSingularBoundary

/-! # Frame data for the Euler and exponential-boundary comparison -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular Bundle CategoryTheory TopologicalSpace
open HodgeLean.Foundations.BundleResolution HodgeLean.Foundations.BundleThom
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Library.ChernWhitney

/-- A covering family of linear charts and their actual first-to-second coordinate scalars. Source:
Bott–Tu, *Differential Forms in Algebraic Topology* (1982), §6 (citation not checked against the
text). -/
structure LineBundleFrameCharts {B : Type} [TopologicalSpace B] (E : I1ComplexBundle B 1) where
  Index : Type
  opens : Index → Opens B
  chart : Index → Trivialization (Fin 1 → ℂ) (TotalSpace.proj :
    TotalSpace (Fin 1 → ℂ) E.fibre → B)
  baseSet : ∀ i, (chart i).baseSet = (opens i : Set B)
  linear : ∀ i, (chart i).IsLinear ℂ
  cover : ∀ x : B, ∃ i, x ∈ opens i
  transition : ∀ i k, C(↑(opens i ⊓ opens k), {z : ℂ // z ≠ 0})
  coordChange : ∀ i k (x : ↑(opens i ⊓ opens k)) (v : Fin 1 → ℂ),
    (chart i).coordChange (chart k) x.1 v = (transition i k x).1 • v

/-- Holomorphic frames whose coordinate changes agree pointwise with the linear bundle charts.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3,
pp. 161–163 (checked against source). -/
def LineBundleFrameCharts.RealizesAnalyticLine
    {Y : Over (Spec ↧ℂ)} [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    {E : I1ComplexBundle (ComplexPoint Y) 1} (D : LineBundleFrameCharts E)
    (A : AnalyticLine Y) : Prop :=
  ∃ e : ∀ i, StageTwo.Frame A (D.opens i),
    ∀ i k, D.transition i k = holomorphicUnitContinuous Y (D.opens i ⊓ D.opens k)
      (transitionUnit (restrictFrame (homOfLE inf_le_left) (e i))
        (restrictFrame (homOfLE inf_le_right) (e k)) (D.opens i ⊓ D.opens k) le_rfl)

/-- Local lifts of one realize a quotient-sheaf extension by the logarithms of the
actual complex coordinate changes. The differences are taken first minus second.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3
and Theorem 11.30 (checked against source). -/
structure LineLogarithmicExtension {B : Type} [TopologicalSpace B]
    {E : I1ComplexBundle B 1} (D : LineBundleFrameCharts E) where
  middle : TopCat.Sheaf AddCommGrpCat (TopCat.of B)
  inclusion : (singularZeroQuotientSequence (TopCat.of B)).X₃ ⟶ middle
  projection : middle ⟶ (TopCat.Sheaf.constantFunctor (TopCat.of B)).obj
    (AddCommGrpCat.of (ULift ℤ))
  zero : inclusion ≫ projection = 0
  exact : (ShortComplex.mk inclusion projection zero).ShortExact
  lift : ∀ i, middle.obj.obj (Opposite.op (D.opens i))
  lift_one : ∀ i, projection.hom.app _ (lift i) =
    (toSheafify (Opens.grothendieckTopology (TopCat.of B))
      ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).app (Opposite.op (D.opens i)) ⟨1⟩
  overlap : ∀ i k, ∃ q : (singularZeroQuotientSequence (TopCat.of B)).X₃.obj.obj
      (Opposite.op (D.opens i ⊓ D.opens k)),
    middle.obj.map (homOfLE inf_le_left).op (lift i) -
      middle.obj.map (homOfLE inf_le_right).op (lift k) = inclusion.hom.app _ q ∧
    (singularQuotientToOne (TopCat.of B)).hom.app _ q =
      (openRawToSingularCochainSheafComplex ℚ (TopCat.of B) (D.opens i ⊓ D.opens k)).f 1
        (logarithmicRawOneCochain (TopCat.of B) (D.opens i ⊓ D.opens k) (D.transition i k))

/-- The extension class to which the rational singular quotient boundary applies. Source: Weibel,
*An Introduction to Homological Algebra* (1994), §3.4 (citation not checked against the text). -/
def LineLogarithmicExtension.cohomologyClass {B : Type} [TopologicalSpace B]
    {E : I1ComplexBundle B 1} {D : LineBundleFrameCharts E} (F : LineLogarithmicExtension D) :
    Sheaf.H.{0} (singularZeroQuotientSequence (TopCat.of B)).X₃ 1 :=
  ShortComplex.ShortExact.extClass.{0} F.exact

/-- A relative cocycle has a logarithmic primitive on each linear bundle chart. The primitive
extends the actual raw logarithmic cochain of the tautological fibre coordinate on the punctured
chart, and its differential is the restricted relative cocycle. Source: Bott–Tu, *Differential Forms
in Algebraic Topology* (1982), §6 (citation not checked against the text); Voisin, *Hodge Theory and
Complex Algebraic Geometry I* (2002), §7.1.3 (checked against source). -/
def HasLineLogarithmicChartLifts {B : Type} [TopologicalSpace B]
    (E : I1ComplexBundle B 1)
    (c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ)).cycles 2) : Prop :=
  ∀ (e : Trivialization (Fin 1 → ℂ) (TotalSpace.proj :
      TotalSpace (Fin 1 → ℂ) E.fibre → B)) (he : e.IsLinear ℂ),
    letI := he
    let T := i1_totalSpace 1 E.fibre
    let W : Opens T := ⟨e.source, e.open_source⟩
    let S := i1_zeroSupport 1 E.fibre
    let hS := i1_zeroSupport_isClosed 1 E.fibre
    let U := W ⊓ (⟨Sᶜ, hS.isOpen_compl⟩ : Opens T)
    let i : U ⟶ W := Opens.infLELeft W _
    let j : openInclusionPair T i ⟶ i1_chartPair 1 E.fibre e :=
      (openIntersectionPairIsoSupportComplement T S hS W).hom
    let f := j ≫ i1_chartNormal 1 E.fibre e
    let k := j ≫ i1_chartInclusion 1 E.fibre e
    ∃ b : (openRawSingularCochainComplex ℚ T W).X 1,
      (openRawSingularRestriction ℚ T i).f 1 b =
        logarithmicRawOneCochain T U (complexNormalCoordinateUnit.comp (TopPair.Hom.snd f).hom) ∧
      (openRawSingularCochainComplex ℚ T W).d 1 2 b =
        (HomologicalComplex.linearDualMap (relativeChainProjection ℚ
          (openInclusionPair T i))).f 2
          ((relativeCochainComplexMap ℚ k).f 2
            ((RelativeCochainComplex ℚ _).iCycles 2 c))

#print axioms LineBundleFrameCharts
#print axioms LineBundleFrameCharts.RealizesAnalyticLine
#print axioms LineLogarithmicExtension
#print axioms LineLogarithmicExtension.cohomologyClass
#print axioms HasLineLogarithmicChartLifts

end HodgeLean.Foundations.Library.ChernWhitney

namespace HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialStepsProofs

open HodgeLean.Foundations.Program HodgeLean.Topology.RationalSheafComparison

/-- The sheafified zero-section pullback of the supplied cocycle, viewed as the morphism
that sends the generator of the constant integer sheaf to its global section.
Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), II.4 and III.1
(checked against source in the comparison supplier). -/
def lineLogarithmicZeroSectionCocycle
    {B : Type} [TopologicalSpace B] (E : I1ComplexBundle B 1)
    (c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ)).cycles 2) :
    (TopCat.Sheaf.constantFunctor (TopCat.of B)).obj (AddCommGrpCat.of (ULift ℤ)) ⟶
      singularCochainSheaf ℚ (TopCat.of B) 2 :=
  let P := TopPair.ofSubset (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ
  let f := HomologicalComplex.linearDualMap (relativeChainProjection ℚ P) ≫
    singularCochainComplexMap ℚ (TopCat.ofHom (i1_zeroSection 1 E.fibre))
  ((integerHomIso (TopCat.of B)).inv.app (singularCochainSheaf ℚ (TopCat.of B) 2))
    ((singularGlobalComparison (TopCat.of B)).f 2
      (f.f 2 ((RelativeCochainComplex ℚ P).iCycles 2 c)))

#print axioms lineLogarithmicZeroSectionCocycle

end HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialStepsProofs
