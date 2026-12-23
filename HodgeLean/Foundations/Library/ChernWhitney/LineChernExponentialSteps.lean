module

public import HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialStepsProofs
public import HodgeLean.Foundations.SingularComparisonNatural
import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian11Normalization

/-! # The Euler class and the rationalized exponential boundary

The comparison for a supplied relative cocycle uses a Hausdorff base with paracompact open subspaces and a
contractible-open basis. The selected Thom class uses compactness. The algebraic specialization gives the pullback
comparison on a smooth projective analytic test space. The implications use the logarithmic transition extension and the
normalized Thom class.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations.BundleResolution HodgeLean.Foundations.BundleThom
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Library.ChernWhitney

/-- Construct a relative cocycle using the actual logarithmic coordinate on the punctured total
space, with the positive complex chart normalization. Source: Bott–Tu, *Differential Forms in
Algebraic Topology* (1982), §6 (citation not checked against the text); Voisin, *Hodge Theory and
Complex Algebraic Geometry I* (2002), §7.1.3 (checked against source). -/
theorem exists_lineLogarithmicRelativeObstruction
    {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (E : I1ComplexBundle B 1) :
    ∃ c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ)).cycles 2,
      HasLineLogarithmicChartLifts E c ∧
        (RelativeCochainComplex ℚ _).homologyπ 2 c = i1_bundleThom 1 E.fibre :=
  LineChernExponentialStepsProofs.exists_lineLogarithmicRelativeObstruction_aux E

/-- The first-minus-second logarithmic overlaps allow a degree-one morphism from the
extension, with differential the negative of the sheafified zero-section cocycle.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3
and Theorem 11.30 (checked against source). -/
theorem lineLogarithmicRelativeObstruction_lift
    {B : Type} [TopologicalSpace B] [T2Space B]
    (hpara : ∀ U : Opens B, ParacompactSpace U)
    (hB : ∀ (x : B) (U : Opens B), x ∈ U →
      ∃ V : Opens B, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (E : I1ComplexBundle B 1) (D : LineBundleFrameCharts E)
    (Q : LineLogarithmicExtension D)
    (c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ)).cycles 2)
    (hc : HasLineLogarithmicChartLifts E c) :
    ∃ m : Q.middle ⟶ singularCochainSheaf ℚ (TopCat.of B) 1,
      Q.inclusion ≫ m = singularQuotientToOne (TopCat.of B) ∧
      m ≫ (singularCochainSheafComplex ℚ (TopCat.of B)).d 1 2 =
        Q.projection ≫ (-LineChernExponentialStepsProofs.lineLogarithmicZeroSectionCocycle E c) :=
  LineChernExponentialStepsProofs.lineLogarithmicRelativeObstruction_lift_aux
    hpara hB E D Q c hc

/-- The two cochain equations for the degree-one morphism give the relative
zero-section comparison with the boundary of the extension.
Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), III.1, Theorem 1.1
(checked against source in the comparison supplier); Weibel,
*An Introduction to Homological Algebra* (1994), §3.4 (citation not checked against the text). -/
theorem lineLogarithmicRelativeObstruction_zeroPullback_of_lift
    {B : Type} [TopologicalSpace B]
    (hB : ∀ (x : B) (U : Opens B), x ∈ U →
      ∃ V : Opens B, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (E : I1ComplexBundle B 1) (D : LineBundleFrameCharts E)
    (Q : LineLogarithmicExtension D)
    (c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ)).cycles 2)
    (m : Q.middle ⟶ singularCochainSheaf ℚ (TopCat.of B) 1)
    (hm : Q.inclusion ≫ m = singularQuotientToOne (TopCat.of B))
    (hd : m ≫ (singularCochainSheafComplex ℚ (TopCat.of B)).d 1 2 =
      Q.projection ≫ (-LineChernExponentialStepsProofs.lineLogarithmicZeroSectionCocycle E c)) :
    HodgeLean.Topology.RationalSheafComparison.comparison (TopCat.of B) hB 2
        (i1_zeroPullback 1 E.fibre ((RelativeCochainComplex ℚ _).homologyπ 2 c)) =
      Sheaf.H.δ.{0} (singularZeroQuotient_shortExact (TopCat.of B)) 1 2 rfl
        Q.cohomologyClass :=
  LineChernExponentialStepsProofs.lineLogarithmicRelativeObstruction_zeroPullback_of_lift_aux
    hB E D Q c m hm hd

/-- The zero-section pullback of the supplied relative obstruction is the boundary of the
extension with the prescribed logarithmic overlap differences.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3
and Theorem 11.30 (checked against source); Bredon, *Sheaf Theory*, 2nd ed. (1997),
III.1, Theorem 1.1 (checked against source in the comparison supplier). -/
theorem lineLogarithmicRelativeObstruction_zeroPullback
    {B : Type} [TopologicalSpace B] [T2Space B]
    (hpara : ∀ U : Opens B, ParacompactSpace U)
    (hB : ∀ (x : B) (U : Opens B), x ∈ U →
      ∃ V : Opens B, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (E : I1ComplexBundle B 1) (D : LineBundleFrameCharts E)
    (Q : LineLogarithmicExtension D)
    (c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ)).cycles 2)
    (hc : HasLineLogarithmicChartLifts E c) :
    HodgeLean.Topology.RationalSheafComparison.comparison (TopCat.of B) hB 2
        (i1_zeroPullback 1 E.fibre ((RelativeCochainComplex ℚ _).homologyπ 2 c)) =
      Sheaf.H.δ.{0} (singularZeroQuotient_shortExact (TopCat.of B)) 1 2 rfl
        Q.cohomologyClass := by
  obtain ⟨m, hm, hd⟩ := lineLogarithmicRelativeObstruction_lift hpara hB E D Q c hc
  exact lineLogarithmicRelativeObstruction_zeroPullback_of_lift hB E D Q c m hm hd

/-- The logarithmic extension of the actual continuous frame transitions gives the Thom Euler class
under the rational singular comparison. Source: Milnor–Stasheff, *Characteristic Classes* (1974),
Theorems 9.3 and 14.10 (citation not checked against the text); Voisin, *Hodge Theory and Complex
Algebraic Geometry I* (2002), §7.1.3 (checked against source). -/
theorem lineFirstChern_eq_logarithmicFrameBoundary
    {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (hpara : ∀ U : Opens B, ParacompactSpace U)
    (hB : ∀ (x : B) (U : Opens B), x ∈ U →
      ∃ V : Opens B, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (E : I1ComplexBundle B 1) (D : LineBundleFrameCharts E)
    (Q : LineLogarithmicExtension D) :
    HodgeLean.Topology.RationalSheafComparison.comparison (TopCat.of B) hB 2
        (lineFirstChern E) =
      Sheaf.H.δ.{0} (singularZeroQuotient_shortExact (TopCat.of B)) 1 2 rfl
        Q.cohomologyClass := by
  obtain ⟨c, hc, hThom⟩ := exists_lineLogarithmicRelativeObstruction E
  have h := lineLogarithmicRelativeObstruction_zeroPullback hpara hB E D Q c hc
  rw [hThom] at h
  exact h

/-- The fixed cup comparison recovers the algebraic specialization on complex points.
Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), III.1, Theorem 1.1
(checked against source in the comparison supplier). -/
theorem lineFirstChern_eq_logarithmicFrameBoundary_cupComparison
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (E : I1ComplexBundle (ComplexPoint Y) 1) (D : LineBundleFrameCharts E)
    (Q : LineLogarithmicExtension D) :
    lineFirstChern E = cupComparison Y 2
      (Sheaf.H.δ.{0} (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint Y)))
        1 2 rfl Q.cohomologyClass) := by
  have h := lineFirstChern_eq_logarithmicFrameBoundary
    (openParacompactSpace Y) (ComplexTopology.finiteType_basis Y) E D Q
  rw [← rationalCohomologyLinearEquivSingular_eq_comparison] at h
  let b : HodgeLean.RealDefs.HQ Y 2 :=
    Sheaf.H.δ.{0} (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint Y)))
      1 2 rfl Q.cohomologyClass
  have he : (rationalCohomologyLinearEquivSingular Y 2).symm (lineFirstChern E) =
      HodgeLean.RealDefs.HQ.linearEquiv Y 2 b := h
  exact ((rationalCohomologyLinearEquivSingular Y 2).symm_apply_eq.mp he).trans
    (bh11_cupComparison_eq_raw Y 2 b).symm

/-- Push the frame extension out by the normalized logarithm quotient map.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3 and
Theorem 11.30 (checked against source); Weibel, *An Introduction to Homological Algebra*
(1994), §3.4 (citation not checked against the text). -/
theorem exists_logarithmicFrameExtension_of_analyticFrames
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (E : I1ComplexBundle (ComplexPoint Y) 1) (D : LineBundleFrameCharts E)
    (A : AnalyticLine Y) (F : FrameExtension A) (h : D.RealizesAnalyticLine A) :
    ∃ Q : LineLogarithmicExtension D,
      Q.cohomologyClass = Sheaf.H.map.{0} (unitRationalQuotient Y) 1 F.picardClass :=
  LineChernExponentialStepsProofs.exists_logarithmicFrameExtension_of_analyticFrames_aux
    Y E D A F h

/-- The Euler class of a pulled-back complex line bundle is the rationalized exponential
boundary of compatible first-to-second analytic frame transitions.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3
and Theorem 11.30 (checked against source). -/
theorem pullbackLineFirstChern_eq_exponentialBoundary
    {B : Type} [TopologicalSpace B]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (E : I1ComplexBundle B 1) (g : C(ComplexPoint Y, B))
    (D : LineBundleFrameCharts (pullbackBundle E g))
    (A : AnalyticLine Y) (F : FrameExtension A) (h : D.RealizesAnalyticLine A) :
    lineFirstChern (pullbackBundle E g) = cupComparison Y 2
      (Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).map
        (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2
        (Sheaf.H.δ.{0} (exponentialSequence Y).choose_spec 1 2 rfl F.picardClass)) := by
  obtain ⟨Q, hQ⟩ :=
    exists_logarithmicFrameExtension_of_analyticFrames Y _ D A F h
  have hb := checkedRationalChern_singularBoundary Y F.picardClass
  rw [checkedRationalChernClass_eq] at hb
  change Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).map
      (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2
      (-(Sheaf.H.δ.{0} (exponentialSequence Y).choose_spec 1 2 rfl F.picardClass)) = _ at hb
  rw [map_neg] at hb
  rw [lineFirstChern_eq_logarithmicFrameBoundary_cupComparison Y _ D Q, hQ,
    ← neg_injective hb]

/-- Evaluate the pullback of the algebraic frames on the actual analytified pullback.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3,
p. 162 (checked against source). -/
theorem exists_analyticFrames_of_evaluatedPullback
    {T : Type} [TopologicalSpace T]
    {Z Y : Over (Spec ↧ℂ)} [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (L : Line Z.left) (f : Y ⟶ Z) (j : C(ComplexPoint Y, T))
    (core : VectorBundleCore ℂ T (Fin 1 → ℂ) L.frameCover.cocycle.I)
    (hbase : ∀ i, j ⁻¹' core.baseSet i =
      Point.overOpen (f.left ⁻¹ᵁ L.frameCover.cocycle.opens i))
    (htransition : ∀ i k (y : ComplexPoint Y),
      y ∈ Point.overOpen (f.left ⁻¹ᵁ
        (L.frameCover.cocycle.opens i ⊓ L.frameCover.cocycle.opens k)) →
      core.coordChange i k (j y) =
        Point.evaluate (f.left ⁻¹ᵁ
            (L.frameCover.cocycle.opens i ⊓ L.frameCover.cocycle.opens k))
          (f.left.app _ (L.frameCover.cocycle.value i k _ inf_le_left inf_le_right :
            Γ(Z.left, L.frameCover.cocycle.opens i ⊓ L.frameCover.cocycle.opens k))) y •
          ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) :
    ∃ D : LineBundleFrameCharts (pullbackBundle (lineOfCore core) j),
      D.RealizesAnalyticLine (AnalyticPullback.analytifiedLine Y (L.pullback f.left)) :=
  LineChernExponentialStepsProofs.exists_analyticFrames_of_evaluatedPullback_aux
    L f j core hbase htransition

#print axioms exists_lineLogarithmicRelativeObstruction
#print axioms lineLogarithmicRelativeObstruction_lift
#print axioms lineLogarithmicRelativeObstruction_zeroPullback_of_lift
#print axioms lineLogarithmicRelativeObstruction_zeroPullback
#print axioms lineFirstChern_eq_logarithmicFrameBoundary
#print axioms lineFirstChern_eq_logarithmicFrameBoundary_cupComparison
#print axioms exists_logarithmicFrameExtension_of_analyticFrames
#print axioms pullbackLineFirstChern_eq_exponentialBoundary
#print axioms exists_analyticFrames_of_evaluatedPullback

end HodgeLean.Foundations.Library.ChernWhitney
