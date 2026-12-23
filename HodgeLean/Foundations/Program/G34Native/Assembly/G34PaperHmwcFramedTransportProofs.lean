module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedProofs
import HodgeLean.Foundations.Program.WeilSpreadingFrame
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedClassSteps
import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps
import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps
import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexPointExt
import HodgeLean.Foundations.Library.Families.FLTMarkedRepProofs

/-! # Transport of analytic generators for the framed fibres -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedProofs

open G34PaperModuliA2W G34PaperHmwc G34HModForgetFrameCarrier BoundaryPeriodTorus
open HodgeLean.Foundations.Library.Families

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)

open scoped CategoryTheory.MonObj in
/-- The conjugate by a pointed `e` of a group endomorphism of the universal fibre respects the group
law of `X` on all points.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.2 (a pointed holomorphic
map of complex tori is a homomorphism; citation not checked against the text), through
`G34PaperModuliU4cPointed.isMonHom_of_pointed`. -/
private theorem isGroupEnd_transported {n : ℕ} (m : B) (X : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (e : Over.mk X.f ≅ ((F).univ m).X) (hzero : FramedZeroAt m X e)
    (u : AbelianEnd ((F).univ m).X) :
    ComplexLatticeRepresentation.IsGroupEnd X.toPolarisedAbelianScheme
      (e.hom ≫ u.hom ≫ e.inv).left := by
  let V := (F).univ m
  letI : GrpObj (Over.mk X.f) := X.L.grpObjOverMk
  letI : IsIntegral V.X.left := V.integral
  letI : Smooth V.X.hom := V.smooth
  letI : IsProjective V.X.hom := V.projective
  haveI := FLTComplexAdapters.isIntegral_left X.toPolarisedAbelianScheme
  haveI := FLTComplexAdapters.isProjective_hom X.toPolarisedAbelianScheme
  have htheta : theta m (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift 0))) =
      (1 : ComplexPoint V.X) := by
    have h : G34PaperHmwcContinuity.graphPeriodPoint m 0 0 = (1 : ComplexPoint V.X) := by
      rw [G34PaperHmwcContinuity.graphPeriodPoint_eq_abelianLatticeLoop]
      change Additive.toMul (oneParameterSubgroup V.X (TopologicalSpace.dim V.X.left) _ 0) = Additive.toMul 0
      exact congrArg Additive.toMul (map_zero _)
    simpa only [G34PaperHmwcContinuity.graphPeriodPoint, Complex.ofReal_zero, zero_smul] using h
  have hone : Point.map e.hom (1 : ComplexPoint (Over.mk X.f)) = 1 := by
    apply Over.OverMorphism.ext
    have hone := congrArg Subtype.val (X.L.overHomToSchemeHomOver_one (𝟙 CSpec))
    change (1 : ComplexPoint (Over.mk X.f)).left = (X.L.one (𝟙 CSpec)).1 at hone
    change (1 : ComplexPoint (Over.mk X.f)).left ≫ e.hom.left = _
    rw [hone]
    exact hzero.trans (congrArg Over.Hom.left htheta)
  haveI : IsMonHom e.hom := G34PaperModuliU4cPointed.isMonHom_of_pointed e.hom hone
  haveI : IsMonHom u.hom := u.isMonHom
  have hcc : (Over.homMk (e.hom ≫ u.hom ≫ e.inv).left (Over.w (e.hom ≫ u.hom ≫ e.inv)) :
      Over.mk X.f ⟶ Over.mk X.f) = e.hom ≫ u.hom ≫ e.inv := Over.OverMorphism.ext rfl
  refine FLTMarkedRepProofs.isGroupEnd_of_isMonHom X.toPolarisedAbelianScheme _
    (Over.w (e.hom ≫ u.hom ≫ e.inv)) ?_
  rw [hcc]
  infer_instance

/-- P8a, the field `rosati` for the transported universal generator: if `e` is pointed, carries the polarisation of
`X` to the cubic chart line, the polarisation of `X` is symmetric, and `u` is an endomorphism of the universal fibre
acting on degree-one rational cohomology by `((F).univ m).W.J`, then every morphism `a` acting on points as
`e.hom ≫ u.hom ≫ e.inv` satisfies the signed Rosati line comparison on the Mumford line of `X`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141) and §2.1 (subsec:moduli, TeX lines 149–150);
checked against source. Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §5.1 (Rosati involution)
and §2.5 (normalized line bundles on a product; citation not checked against the text). -/
theorem transportedGenerator_rosati_aux {n : ℕ} (m : B) (X : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (e : Over.mk X.f ≅ ((F).univ m).X) (hzero : FramedZeroAt m X e) (hcubic : FramedCubicAt m X e)
    (hsym : Polarisation.IsSymmetric X.f X.L X.pol) (u : AbelianEnd ((F).univ m).X)
    (hu : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap u.hom)) 1 =
      ((F).univ m).W.J) :
    ∀ a : Over.mk X.f ⟶ Over.mk X.f, Point.map a = Point.map (e.hom ≫ u.hom ≫ e.inv) →
      ∀ positive : Bool,
        Nonempty (HodgeLean.Foundations.Library.Analytic.AnalyticLineComparison
          (Over.mk (CategoryTheory.Limits.pullback.fst X.f X.f ≫ X.f))
          (rosatiSecondLine X.toPolarisedAbelianScheme
            (signedGenerator X.toPolarisedAbelianScheme a positive))
          (rosatiFirstLine X.toPolarisedAbelianScheme
            (signedGenerator X.toPolarisedAbelianScheme a (!positive)))) := by
  intro a ha positive
  obtain rfl : a = e.hom ≫ u.hom ≫ e.inv := Over.hom_ext_of_point_map ha
  exact WeilAnalyticGeneratorFieldInputs.rosatiLineComparison_of_iso _ _ _
    (WeilAnalyticGeneratorClassSteps.rosatiLines_iso_of_classRosatiSkew _ _
      (isGroupEnd_transported m X e hzero u)
      (G34PaperHmwcFramedClassSteps.transportedGenerator_classRosatiSkew m X e
        ((G34PaperHmwcFramedClassSteps.polarisationClass_of_framedCubicAt m X e hcubic).imp
          fun _ h ↦ h.2) u hu) positive)

/-- P8a, the remaining fields: if `e` is pointed, the polarisation of `X` is symmetric, `u` is an endomorphism of
the universal fibre acting on degree-one rational cohomology by `((F).univ m).W.J`, and the signed Rosati line
comparison holds for the conjugate `e.hom ≫ u.hom ≫ e.inv`, then this conjugate acts on the points of `X` as an
analytic generator of signature `4`. Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141) and §2.1
(subsec:moduli, TeX lines 149–150); checked against source. Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), §1.2 (analytic and rational representations) and §1.4 (a pointed holomorphic map of complex tori is a
homomorphism); citation not checked against the text. -/
theorem analyticGenerator_of_transportedRosati_aux {n : ℕ} (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ m).X)
    (hzero : FramedZeroAt m X e) (hsym : Polarisation.IsSymmetric X.f X.L X.pol)
    (u : AbelianEnd ((F).univ m).X)
    (hu : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap u.hom)) 1 =
      ((F).univ m).W.J)
    (hR : ∀ a : Over.mk X.f ⟶ Over.mk X.f, Point.map a = Point.map (e.hom ≫ u.hom ≫ e.inv) →
      ∀ positive : Bool,
        Nonempty (HodgeLean.Foundations.Library.Analytic.AnalyticLineComparison
          (Over.mk (CategoryTheory.Limits.pullback.fst X.f X.f ≫ X.f))
          (rosatiSecondLine X.toPolarisedAbelianScheme
            (signedGenerator X.toPolarisedAbelianScheme a positive))
          (rosatiFirstLine X.toPolarisedAbelianScheme
            (signedGenerator X.toPolarisedAbelianScheme a (!positive))))) :
    Nonempty (AnalyticGenerator 4 X.toPolarisedAbelianScheme (Point.map (e.hom ≫ u.hom ≫ e.inv))) := by
  let V := (F).univ m
  letI : IsIntegral V.X.left := V.integral
  letI : Smooth V.X.hom := V.smooth
  letI : IsProjective V.X.hom := V.projective
  haveI := FLTComplexAdapters.isIntegral_left X.toPolarisedAbelianScheme
  haveI := FLTComplexAdapters.isProjective_hom X.toPolarisedAbelianScheme
  have hG := isGroupEnd_transported m X e hzero u
  have hcc : (Over.homMk (e.hom ≫ u.hom ≫ e.inv).left (Over.w (e.hom ≫ u.hom ≫ e.inv)) :
      Over.mk X.f ⟶ Over.mk X.f) = e.hom ≫ u.hom ≫ e.inv := Over.OverMorphism.ext rfl
  obtain ⟨A, hA⟩ := WeilAnalyticGeneratorFieldSteps.exists_lieAction_of_isGroupEnd
    X.toPolarisedAbelianScheme _ (Over.w (e.hom ≫ u.hom ≫ e.inv)) hG
  rw [hcc] at hA
  obtain ⟨hdim, htr⟩ :=
    G34PaperHmwcFramedClassSteps.transportedGenerator_lieTrace m X e hzero u hu
  have hU : homPullback u.hom 1 = V.W.J := LinearMap.ext fun x ↦
    (Motives.homPullback_eq_sheafPullback u.hom 1 x).trans
      ((CupProductOfNatural.sheafPullbackLinear_apply _ 1 x).symm.trans
        (congrArg (fun g ↦ g x) hu))
  have hid1 : ∀ y, homPullback e.inv 1 (homPullback e.hom 1 y) = y := fun y ↦ by
    rw [← LinearMap.comp_apply, ← spec_homPullback_comp, e.inv_hom_id, spec_homPullback_id,
      LinearMap.id_apply]
  have hid2 : ∀ x, homPullback e.hom 1 (homPullback e.inv 1 x) = x := fun x ↦ by
    rw [← LinearMap.comp_apply, ← spec_homPullback_comp, e.hom_inv_id, spec_homPullback_id,
      LinearMap.id_apply]
  have hJ : ∀ y, V.W.J (V.W.J y) = (-3 : ℚ) • y := fun y ↦ by
    have h := congrArg (fun f ↦ f y) V.W.J_sq
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using h
  have hsq : homPullback (e.hom ≫ u.hom ≫ e.inv) 1 ∘ₗ homPullback (e.hom ≫ u.hom ≫ e.inv) 1 =
      (-3 : ℚ) • LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, spec_homPullback_comp, hU, hid1, hJ, map_smul, hid2,
      LinearMap.smul_apply, LinearMap.id_apply]
  have hsquare := WeilAnalyticGeneratorClassSteps.squareRelation_of_homPullback_sq
    X.toPolarisedAbelianScheme (e.hom ≫ u.hom ≫ e.inv) hG hsq
  have hmul := WeilAnalyticGeneratorFieldSteps.map_mul_of_isGroupEnd X.toPolarisedAbelianScheme
    _ (Over.w (e.hom ≫ u.hom ≫ e.inv)) hG
  rw [hcc] at hmul
  exact ⟨{
    holomorphic := WeilAnalyticGeneratorFieldSteps.holomorphic_pointMap _ _
    map_mul := hmul
    square := hsquare
    lieAction := A
    exponential := hA
    trace_zero := htr A hA
    dim_eq := hdim
    symmetric := hsym
    rosati := fun a ha positive ↦ Classical.choice (hR a ha positive) }⟩

/-- P8a, the fields `map` and `data` at one point: if `e` is pointed, carries the polarisation of `X` to the cubic
chart line, and the polarisation of `X` is symmetric, then `X` has an analytic generator `j` of signature `4` whose
transport by `e` acts on degree-one rational cohomology by `((F).univ m).W.J`. Source: G34 v1.5, Definition 2.1
(def:weiltype, TeX lines 139–141) and §2.1 (subsec:moduli, TeX lines 149–150); checked against source.
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.2 (analytic representation; homomorphisms of
complex tori from lattice maps) and §5.1 (Rosati involution); citation not checked against the text. -/
theorem exists_transportedGenerator_aux {n : ℕ} (m : B) (X : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (e : Over.mk X.f ≅ ((F).univ m).X) (hzero : FramedZeroAt m X e) (hcubic : FramedCubicAt m X e)
    (hsym : Polarisation.IsSymmetric X.f X.L X.pol) :
    ∃ (j : ComplexPoint (Over.mk X.f) → ComplexPoint (Over.mk X.f)) (hj : Continuous j),
      Nonempty (AnalyticGenerator 4 X.toPolarisedAbelianScheme j) ∧
      CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom ((Point.continuousMap e.hom).comp
        ((⟨j, hj⟩ : C(ComplexPoint (Over.mk X.f), ComplexPoint (Over.mk X.f))).comp
          (Point.continuousMap e.inv)))) 1 = ((F).univ m).W.J := by
  obtain ⟨u, hu⟩ := G34PaperHmwcFramedGenerator.exists_universalGenerator m
  have hj : Continuous (Point.map (e.hom ≫ u.hom ≫ e.inv)) :=
    (Point.continuousMap (e.hom ≫ u.hom ≫ e.inv)).continuous
  refine ⟨Point.map (e.hom ≫ u.hom ≫ e.inv), hj,
    analyticGenerator_of_transportedRosati_aux m X e hzero hsym u hu
      (transportedGenerator_rosati_aux m X e hzero hcubic hsym u hu), ?_⟩
  exact (congrArg (fun g ↦ CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom g) 1)
    (G34PaperHmwcFramedGenerator.transportedPoint_conj e u.hom hj)).trans hu

/-- P8a and P8b at every point: prescribed framed fibres with symmetric polarisations carry prescribed analytic
generators.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141) and §2.1 (subsec:moduli, TeX lines 149–150);
checked against source; `exists_transportedGenerator_aux`, `prescribedNative_of_transportedGenerator_aux`. -/
theorem exists_prescribedAnalyticGenerators_aux {n : ℕ} (D : PrescribedFramedFibres n)
    (hsym : ∀ m, Polarisation.IsSymmetric (D.obj m).f (D.obj m).L (D.obj m).pol) :
    Nonempty (PrescribedAnalyticGenerators D) := by
  choose j hj hgen hJ using fun m ↦
    exists_transportedGenerator_aux m (D.obj m) (D.objIso m) (D.zero m) (D.cubic m) (hsym m)
  exact ⟨⟨j, fun m ↦ (hgen m).some, fun m a ha ↦
    prescribedNative_of_transportedGenerator_aux m (D.obj m) (D.objIso m) (j m) (hj m) (hJ m) a ha⟩⟩

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedProofs

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedProofs.transportedGenerator_rosati_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedProofs.analyticGenerator_of_transportedRosati_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedProofs.exists_transportedGenerator_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedProofs.exists_prescribedAnalyticGenerators_aux
