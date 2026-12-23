module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34NativeJointProofs

/-! # G34 pointwise Joint for U10

The joint assembly takes algebraic line isomorphisms on the fixed graph fibres.
The cubic theta presentation supplies the pointwise data for the ordered, adapted
fibres and native action needed by U10. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Library.Analytic
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

open G34PaperHmwc G34PaperModuliA2W

local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "Cover" => ((Fin 4 ⊕ Fin 4) → ℂ)

/-- J1. The specified division sections form a full level basis on the actual graph group.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6 (fibres over the ball,
TeX line 371), checked against source. -/
theorem jointGraphLevel_isBasis
    {n : ℕ} (hn : 3 ≤ n) (m : wtr_Domain 4) :
    let L := relativeGroupLawOfGrpObj ℂ X[m].hom
    (L.one (𝟙 CSpec)).1 = (jointGraphPoint m 0).left ∧
    IsLevelBasis L 8 n (jointGraphLevel m n) :=
  G34NativeJointProofs.jointGraphLevel_isBasis_aux hn m

/-- J2. The hyperplane pullback of the chosen cubic embedding is the FLT polarization line.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6 (lem:locus,
TeX line 357), checked against source for the projective setting. -/
theorem jointGraphCubic_properties
    (m : wtr_Domain 4) : JointGraphCubicProperties m :=
  G34NativeJointProofs.jointGraphCubic_properties_aux m

/-- J3. The retained sections on a pointwise polarised fibre give the indexed Schrödinger frame.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150), checked against source for the
polarized level fibres, and Mumford, *Abelian Varieties* (1970), §23, Theorem 1
(theta group, citation from O1.4). Use the index and certificate from O1.1. -/
theorem jointGraphSchrodingerFrame_of_retainedPresentation
    {b : wtr_Domain 4} {n : ℕ} (w : (graphCubeFrameAt b).domain)
    (e : Fin ((graphCubeFrameAt b).n + 1) ≃ (Fin 8 → ZMod 3))
    (hTheta : GraphCubeThetaPresentation (graphCubeFrameAt b).values (graphCubeFrameAt b).basis e)
    (A : PolarisedAbelianScheme 8 (g34N + 1) n ℂ) (δ : Over.mk A.f ≅ X[w.val])
    (P : A.pol.ProjPresentation A.f (graphCubeFrameAt b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let t := 𝟙 CSpec
    ∃ F : Polarisation.SchrodingerFrame A.f A.L A.pol t g34Delta,
      ∀ i, F.σ (e i) =
        (Scheme.Modules.pullbackLocalSection (pullback.fst A.f t) (P.σ i) :
          Γ((Scheme.Modules.pullback (pullback.fst A.f t)).obj A.pol,
            (pullback.fst A.f t) ⁻¹ᵁ ⊤)) :=
  G34NativeJointProofs.jointGraphSchrodingerFrame_of_retainedPresentation_aux w e hTheta A δ P hP

/-- J3. Install an adapted frame on the very same graph polarization with its ordered level.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150), checked against source for the
polarized level fibres. The normalized cubic basis is in `GraphCubeFrameData.thetaPresentation`. -/
theorem jointGraph_exists_adaptedFrame
    {n : ℕ} (m : wtr_Domain 4)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) :
    ∃ F : FramedPolarisedAbelianScheme 8 g34N n ℂ,
      F.toPolarisedAbelianScheme = jointGraphPolarisedFibre m n hLevel hCubic ∧
      F.IsThetaAdapted g34Delta g34FrameIndex :=
  G34NativeJointProofs.jointGraph_exists_adaptedFrame_aux m hLevel hCubic

/-- J4. Realize the root action on the graph, retaining its point action, degree-one pullback
and the Lie data read by the pointwise order installer.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141) and §2.1
(subsec:moduli, TeX line 150), checked against source. -/
theorem jointGraph_exists_nativeGenerator
    {n : ℕ} (m : wtr_Domain 4)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) :
    let X := jointGraphPolarisedFibre m n hLevel hCubic
    let V := Fin (TopologicalSpace.dim X[m].left) → ℂ
    ∃ (a : X[m] ⟶ X[m]) (A : V →ₗ[ℂ] V),
      (∀ v, Point.map a (jointGraphPoint m v) = jointGraphPoint m (jointGraphRootLift m v)) ∧
      CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap a)) 1 =
        (boundary_g34_universalFamily.univ m).W.J ∧
      (∀ p q,
        overHomToSchemeHomOver (Point.map a (schemeHomOverToOverHom (X.L.mul (𝟙 CSpec)
          (overHomToSchemeHomOver p) (overHomToSchemeHomOver q)))) =
        X.L.mul (𝟙 CSpec) (overHomToSchemeHomOver (Point.map a p))
          (overHomToSchemeHomOver (Point.map a q))) ∧
      SquareRelation X (Point.map a) ∧
      (let Y := Over.mk X.f
       letI : IsIntegral Y.left := (boundary_g34_universalFamily.univ m).integral
       letI : Smooth Y.hom := (boundary_g34_universalFamily.univ m).smooth
       letI : IsProjective Y.hom := (boundary_g34_universalFamily.univ m).projective
       letI := X.L.grpObjOverMk
       ∀ v, Point.map a (complexExponential Y (TopologicalSpace.dim Y.left) v).toMul =
         (complexExponential Y (TopologicalSpace.dim Y.left) (A v)).toMul) ∧
      LinearMap.trace ℂ V A = 0 :=
  G34NativeJointProofs.jointGraph_exists_nativeGenerator_aux m hLevel hCubic

/-- J5. Compare inversion of the exact cubic line with the line itself on the graph.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141) and §2.1
(subsec:moduli, TeX line 150), checked against source for the polarization.
The symmetry uses the cubic of the normalized graph theta factor. -/
theorem jointGraph_analyticSymmetry
    {n : ℕ} (m : wtr_Domain 4)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) :
    let X := jointGraphPolarisedFibre m n hLevel hCubic
    Nonempty (AnalyticLineComparison X[m]
      ((Scheme.Modules.pullback (Polarisation.negMor X.f X.L)).obj X.pol) X.pol) :=
  G34NativeJointProofs.jointGraph_analyticSymmetry_aux m hLevel hCubic

/-- J6. Compare the signed Mumford lines analytically on the product of the same graph fibre.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141), checked against
source for the Rosati identity. -/
theorem jointGraph_analyticGeneratorRosati
    {n : ℕ} (m : wtr_Domain 4)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) (a : X[m] ⟶ X[m])
    (ha : ∀ v, Point.map a (jointGraphPoint m v) = jointGraphPoint m (jointGraphRootLift m v)) :
    let X := jointGraphPolarisedFibre m n hLevel hCubic
    ∀ positive : Bool, Nonempty (AnalyticLineComparison (Over.mk (pullback.fst X.f X.f ≫ X.f))
      (rosatiSecondLine X (signedGenerator X a positive))
      (rosatiFirstLine X (signedGenerator X a (!positive)))) :=
  G34NativeJointProofs.jointGraph_analyticGeneratorRosati_aux m hLevel hCubic a ha

/-- Joint. Assemble the marked fibres for U10 from the algebraic inversion and signed
Mumford-line comparisons. The signed comparisons supply `GeneratorRosati` for the pointwise
installer on the chosen graph object and generator.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6 (thm:transfer,
TeX lines 369–371), checked against source for the period family. -/
theorem exists_nativeJointMarkedFibres
    {n : ℕ} (hn : 3 ≤ n)
    (hSymm : ∀ (m : wtr_Domain 4)
      (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
      (hCubic : JointGraphCubicProperties m),
      let X := jointGraphPolarisedFibre m n hLevel hCubic
      Nonempty (((Scheme.Modules.pullback (Polarisation.negMor X.f X.L)).obj X.pol) ≅ X.pol))
    (hRosati : ∀ (m : wtr_Domain 4)
      (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
      (hCubic : JointGraphCubicProperties m) (a : X[m] ⟶ X[m]),
      (∀ v, Point.map a (jointGraphPoint m v) = jointGraphPoint m (jointGraphRootLift m v)) →
      let X := jointGraphPolarisedFibre m n hLevel hCubic
      ∀ b : Bool, Nonempty (rosatiSecondLine X (signedGenerator X a b) ≅
        rosatiFirstLine X (signedGenerator X a (!b)))) : Nonempty (MarkedFibres n) :=
  G34NativeJointProofs.exists_nativeJointMarkedFibres_aux hn hSymm hRosati

#print axioms jointGraphLevel_isBasis
#print axioms jointGraphCubic_properties
#print axioms jointGraphSchrodingerFrame_of_retainedPresentation
#print axioms jointGraph_exists_adaptedFrame
#print axioms jointGraph_exists_nativeGenerator
#print axioms jointGraph_analyticSymmetry
#print axioms jointGraph_analyticGeneratorRosati
#print axioms exists_nativeJointMarkedFibres

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
