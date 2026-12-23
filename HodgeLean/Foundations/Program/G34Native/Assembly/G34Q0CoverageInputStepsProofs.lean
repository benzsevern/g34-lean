module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34GraphMarkedThetaModel
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimClassifyingChartDefs
public import HodgeLean.Foundations.Library.Families.ThetaAppellHumbertClassification
public import HodgeLean.Foundations.Program.TorusAlgebraizationB52TwistedTranslation
public import HodgeLean.Foundations.Algebraic.HolomorphicBijectionIso
public import HodgeLean.Foundations.Library.Analytic.GAGALineIsomorphism
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
public import HodgeLean.Foundations.Library.Families.RelativeTorusNormalizedProductProofs
public import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionSteps
public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneAtlas
import HodgeLean.Foundations.Program.SchoenProjectiveBaseIso
import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyGroupComparison
import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPI
import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyBaseChange
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphic
import HodgeLean.Foundations.AnalyticDivisorAlgebraic2
import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpace
import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceBase
import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceRemmert
import HodgeLean.Foundations.Library.Analytic.Analytification
import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.HolomorphicInverse
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeLean.Foundations.Program.G34Native.Assembly.G34CubicLineAppellHumbert
import HodgeLean.Foundations.Program.G34Native.Assembly.G34GraphReferenceThetaPresentation
import HodgeLean.Foundations.Library.Families.ThetaReferencePresentation
import HodgeLean.Adapters.AbelianHomPullback
import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0HoloSteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aReductionSteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimOrdinaryChart
import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimNativeWitness
import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceRemmertProper
import HodgeLean.Foundations.LefschetzOneOne.AnalytifyModulesIso
import all HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0CoverageInputStepsSupport

/-! # Proofs for the one-step inputs of the G34 Q0 unit 8 inputs L1–L3
-/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace
open HodgeLean.Papers HodgeLean.Adapters HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34Q0CoverageInputSteps

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod G34PaperHmwcContinuity G34PaperQuotient

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "I" => ((Fin 4 ⊕ Fin 4) × Fin 2)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "E₀" => weil_period_E (weil_period_diag 3 1)
local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)
local notation "Cover" => ((Fin 4 ⊕ Fin 4) → ℂ)
local notation "graphPoint" => fun m v ↦
  theta m (QuotientAddGroup.mk (Submodule.mkQ (filtration m) (graphQuotientLift v)))

/-! ## Steps of L1 -/

/-- Proofs for L1.0(a): the Weil pair of `D` at `m` presents the paper fibre at the
classifying point of `m`, and its fibre isomorphism followed by `D.objIso m` is `K.paperIso`.
Source: G34 v1.5, §2.1 `subsec:moduli` and proof of Theorem `thm:transfer`, TeX 149–150 and 371
(checked against source). -/
theorem paperPoint_objPair_fibreIso_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) (m : B) :
    ∃ hcl : (K.ptK ℂ (𝟙 _) (objPair D.obj D.thetaType D.w m)).1 =
        (K.paperPoint D hc m).left ≫ (paperModuliOpens K.ptK D.obj D.thetaType D.w).ι,
      (PaperFibrePresentation.fibreIso
          (⟨objPair D.obj D.thetaType D.w m, hcl⟩ : PaperFibrePresentation K D (K.paperPoint D hc m))
          hn ≪≫ D.objIso m) = K.paperIso D hn hc m := by
  refine ⟨(IsOpenImmersion.lift_fac _ _ _).symm, ?_⟩
  simp only [PaperFibrePresentation.fibreIso, WeilModel.paperIso, pullbackClassifyingFibreIso,
    MarkedFibres.ordinaryIso, G34HModForgetFrameCarrier.classifyingFibreIso]
  rfl

/-- Proofs for L1.0(b): the paper fibre at the classifying point of `m` is projective.
Source: G34 v1.5, proof of Theorem `thm:transfer`, TeX 371 (checked against source). -/
theorem paperPoint_fibre_isProjective_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) (m : B) :
    IsProjective (paperFibre K D hn (K.paperPoint D hc m)).hom := by
  let e := K.paperIso D hn hc m
  have : IsProjective ((F).univ m).X.hom := ((F).univ m).projective
  have : IsIso e.hom.left := ((Over.forget CSpec).mapIso e).isIso_hom
  rw [← Over.w e.hom]
  exact s2_projective_precomp_iso e.hom.left ((F).univ m).X.hom

open CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
  CategoryTheory.MonoidalCategory in
/-- A map of relative group objects over a base map that respects multiplication carries the
unit section to the unit section. -/
private theorem unit_comp_of_relative_mul {S T : Scheme.{0}}
    {X : Over S} {Y : Over T} [GrpObj X] [GrpObj Y]
    (g : S ⟶ T) (f : X.left ⟶ Y.left) (h : X.hom ≫ g = f ≫ Y.hom)
    (hmul : μ[X].left ≫ f =
      pullback.map X.hom X.hom Y.hom Y.hom f f g h h ≫ μ[Y].left) :
    η[X].left ≫ f = g ≫ η[Y].left := by
  let W : Over S := 𝟙_ (Over S)
  let push (p : W ⟶ X) : Over.mk (W.hom ≫ g) ⟶ Y :=
    Over.homMk (p.left ≫ f) (by rw [Category.assoc, ← h, Over.w_assoc]; rfl)
  have hpush (x y : W ⟶ X) : push (x * y) = push x * push y := by
    apply Over.OverMorphism.ext
    simp only [push, Hom.mul_def, Over.homMk_left, Over.comp_left, Over.lift_left,
      Category.assoc, hmul]
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have hid : push 1 * push 1 = push 1 := (hpush 1 1).symm.trans (congrArg push (one_mul 1))
  have hone : push 1 = 1 := mul_left_cancel (a := push 1) (hid.trans (mul_one _).symm)
  have hleft : (𝟙 S ≫ η[X].left) ≫ f = (𝟙 S ≫ g) ≫ η[Y].left := congrArg Over.Hom.left hone
  have e1 : 𝟙 S ≫ η[X].left = η[X].left := Category.id_comp _
  have e2 : 𝟙 S ≫ g = g := Category.id_comp _
  rw [e1, e2] at hleft
  exact hleft

open CategoryTheory.Limits CategoryTheory.MonoidalCategory GoodReductionJacobian NeronModelInfra
  HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily in
set_option maxHeartbeats 400000 in
/-- The canonical glued-family comparison at a complex test object carries the unit section of
the fibre to the unit section of the test object. -/
private theorem ordinaryTestIso_one {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    (X : PolarisedAbelianScheme.Satisfying 8 (G34PaperModuliA2W.g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally G34PaperModuliA2W.g34Delta) ℂ) :
    η[(b1_baseChange (M.family hn) (M.pt ℂ (𝟙 _) X).1).total].left ≫
      (M.testIso hn ℂ (𝟙 _) X).hom.left = (X.val.L.one (𝟙 _)).1 := by
  let q := (M.pt ℂ (𝟙 _) X).1
  let A := M.family hn
  let e := M.testIso hn ℂ (𝟙 _) X
  let p := pullback.fst A.total.hom q
  let o : Spec (CommRingCat.of ℂ) := (default : PrimeSpectrum ℂ)
  obtain ⟨U, hU⟩ := exists_affineOpens_mem (q o)
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_fromSpec q U (by
    rintro _ ⟨z, rfl⟩
    exact (Subsingleton.elim o z) ▸ hU)
  let hQ := G34HModForgetFrameCarrier.thetaTypeLocally_stable
    (N := G34PaperModuliA2W.g34N) (n := n) G34PaperModuliA2W.g34Delta
  let hn' : IsUnit ((n : ℕ) : ℂ) := G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn
  let D := affineLocalAbelianData hn hQ hn' M.fine
  let j := colimit.ι D.glue.functor U
  let σ := Spec.map (CommRingCat.ofHom ψ)
  let u := (piece M.fine U).val
  let Y : Over (↑U.1 : Scheme.{0}) := Over.mk (u.f ≫ U.2.isoSpec.inv)
  let : GrpObj Y := transportGrpObj u.L U.2.isoSpec
  have hs := (M.fine.gluedFamily_fibreIso_spec hn hQ hn' ℂ (𝟙 _) X).1
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨f, hf, hproj⟩ := hs ℂ (RingHom.id ℂ) U ψ
    (by simpa only [hid, Category.id_comp] using hψ) X.val
    ((PolarisedAbelianScheme.IsPullback.congr_and_id (S' := ℂ)).2 X.val) (𝟙 X.val.A)
    ((isLocalPullbackHom_id X.val).congr_base hid.symm)
  have hpExact :
      (M.fine.gluedFamily_fibreIso hn hQ hn' ℂ (𝟙 _) X).inv.left ≫
        pullback.fst (M.fine.gluedFamily hn hQ hn').total.hom (M.pt ℂ (𝟙 _) X).1 =
      f ≫ colimit.ι (gluingData hn hQ hn' M.fine).functor U := by
    simpa only [Category.id_comp] using hproj
  have hp : e.inv.left ≫ p = f ≫ j := hpExact
  let E := Iso.refl (Spec (CommRingCat.of ℂ))
  let V := Over.mk (X.val.f ≫ E.inv)
  let : GrpObj V := transportGrpObj X.val.L E
  have hfSq : IsPullback f X.val.f u.f σ := by
    obtain ⟨h, _, _, _⟩ := hf
    exact h
  have hbase : V.hom ≫ (σ ≫ U.2.isoSpec.inv) = f ≫ Y.hom := by
    change (X.val.f ≫ E.inv) ≫ (σ ≫ U.2.isoSpec.inv) = f ≫ u.f ≫ U.2.isoSpec.inv
    simp only [E, Iso.refl_inv, Category.comp_id, ← Category.assoc, hfSq.w]
  have hfOne : η[V].left ≫ f = (σ ≫ U.2.isoSpec.inv) ≫ η[Y].left :=
    unit_comp_of_relative_mul (X := V) (Y := Y) _ f hbase
      (transport_mul_transition E U.2.isoSpec hf hbase)
  have hjOne : η[Y].left ≫ j = U.1.ι ≫ η[A.total].left :=
    unit_comp_of_relative_mul (X := Y) (Y := A.total) U.1.ι j
      (D.glue.isPullback_natTrans_ι_toBase U).w
      (M.fine.gluedFamily_mul_on_affinePiece hn hQ hn' U)
  have hVone : η[V].left = (X.val.L.one (𝟙 _)).1 := by
    have h1 : (𝟙_ (Over (Spec (CommRingCat.of ℂ)))).hom ≫ E.hom = 𝟙 _ := Category.comp_id _
    exact (transport_one_left X.val.L E).trans (congrArg (fun t ↦ (X.val.L.one t).1) h1)
  have hInv : (X.val.L.one (𝟙 _)).1 ≫ e.inv.left = η[(b1_baseChange A q).total].left := by
    apply pullback.hom_ext
    · change ((X.val.L.one (𝟙 _)).1 ≫ e.inv.left) ≫ p =
        η[(b1_baseChange A q).total].left ≫ p
      have s1 : ((X.val.L.one (𝟙 _)).1 ≫ e.inv.left) ≫ p =
          (X.val.L.one (𝟙 _)).1 ≫ (e.inv.left ≫ p) := Category.assoc _ _ _
      have s2 : (X.val.L.one (𝟙 _)).1 ≫ (e.inv.left ≫ p) = (X.val.L.one (𝟙 _)).1 ≫ (f ≫ j) :=
        congrArg ((X.val.L.one (𝟙 _)).1 ≫ ·) hp
      have s3 : (X.val.L.one (𝟙 _)).1 ≫ (f ≫ j) = η[V].left ≫ (f ≫ j) :=
        congrArg (· ≫ (f ≫ j)) hVone.symm
      have s4 : η[V].left ≫ (f ≫ j) = (η[V].left ≫ f) ≫ j := (Category.assoc _ _ _).symm
      have s5 : (η[V].left ≫ f) ≫ j = ((σ ≫ U.2.isoSpec.inv) ≫ η[Y].left) ≫ j :=
        congrArg (· ≫ j) hfOne
      have s6 : ((σ ≫ U.2.isoSpec.inv) ≫ η[Y].left) ≫ j =
          (σ ≫ U.2.isoSpec.inv) ≫ (η[Y].left ≫ j) := Category.assoc _ _ _
      have s7 : (σ ≫ U.2.isoSpec.inv) ≫ (η[Y].left ≫ j) =
          (σ ≫ U.2.isoSpec.inv) ≫ (U.1.ι ≫ η[A.total].left) :=
        congrArg ((σ ≫ U.2.isoSpec.inv) ≫ ·) hjOne
      have s8 : (σ ≫ U.2.isoSpec.inv) ≫ (U.1.ι ≫ η[A.total].left) =
          σ ≫ (U.2.isoSpec.inv ≫ (U.1.ι ≫ η[A.total].left)) := Category.assoc _ _ _
      have s9 : U.2.isoSpec.inv ≫ (U.1.ι ≫ η[A.total].left) =
          (U.2.isoSpec.inv ≫ U.1.ι) ≫ η[A.total].left := (Category.assoc _ _ _).symm
      have s10 : σ ≫ ((U.2.isoSpec.inv ≫ U.1.ι) ≫ η[A.total].left) =
          (σ ≫ (U.2.isoSpec.inv ≫ U.1.ι)) ≫ η[A.total].left := (Category.assoc _ _ _).symm
      have s11 : (σ ≫ (U.2.isoSpec.inv ≫ U.1.ι)) ≫ η[A.total].left = q ≫ η[A.total].left :=
        congrArg (· ≫ η[A.total].left) hψ.symm
      have s12 : q ≫ η[A.total].left = η[(b1_baseChange A q).total].left ≫ p :=
        (b1_baseChange_one_fst A q).symm
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans
        ((congrArg (σ ≫ ·) s9).trans (s10.trans (s11.trans s12))))))))))
    · change ((X.val.L.one (𝟙 _)).1 ≫ e.inv.left) ≫ pullback.snd A.total.hom q =
        η[(b1_baseChange A q).total].left ≫ pullback.snd A.total.hom q
      have heSnd : e.inv.left ≫ pullback.snd A.total.hom q = X.val.f := Over.w e.inv
      have t1 : ((X.val.L.one (𝟙 _)).1 ≫ e.inv.left) ≫ pullback.snd A.total.hom q =
          (X.val.L.one (𝟙 _)).1 ≫ (e.inv.left ≫ pullback.snd A.total.hom q) :=
        Category.assoc _ _ _
      have t2 : (X.val.L.one (𝟙 _)).1 ≫ (e.inv.left ≫ pullback.snd A.total.hom q) =
          (X.val.L.one (𝟙 _)).1 ≫ X.val.f := congrArg ((X.val.L.one (𝟙 _)).1 ≫ ·) heSnd
      have t3 : (X.val.L.one (𝟙 _)).1 ≫ X.val.f = 𝟙 _ := (X.val.L.one (𝟙 _)).2
      have t4 : η[(b1_baseChange A q).total].left ≫ pullback.snd A.total.hom q = 𝟙 _ :=
        Over.w η[(b1_baseChange A q).total]
      exact t1.trans (t2.trans (t3.trans t4.symm))
  have key : (X.val.L.one (𝟙 _)).1 ≫ e.inv.left ≫ e.hom.left = (X.val.L.one (𝟙 _)).1 := by
    rw [← Over.comp_left, e.inv_hom_id, Over.id_left]
    exact Category.comp_id _
  calc _ = ((X.val.L.one (𝟙 _)).1 ≫ e.inv.left) ≫ e.hom.left :=
        congrArg (· ≫ e.hom.left) hInv.symm
    _ = _ := (Category.assoc _ _ _).trans key

open CategoryTheory.Limits in
set_option maxHeartbeats 400000 in
/-- Pulling a fibre comparison back along the classifying base change keeps the unit point. -/
private theorem pullbackClassifyingFibreIso_one {M M' X : Over CSpec} [GrpObj X]
    (A : RelativeAbelianScheme M.left) (c : M' ⟶ M) (q : ComplexPoint M) (x : ComplexPoint M')
    (hq : q = x ≫ c) (e : (b1_complexFiber A q).total ≅ X) (he : Point.map e.hom 1 = 1) :
    Point.map (pullbackClassifyingFibreIso c A q x hq e).hom 1 = 1 := by
  subst hq
  let d := b1_complexFiber_baseChangeIso A c x
  obtain ⟨i, hi, hiFst⟩ := b1_baseChange_comp_iso A c.left x.left
  have heFst : d.inv.left ≫ pullback.fst A.total.hom (x.left ≫ c.left) =
      pullback.fst (pullback.snd A.total.hom c.left) x.left ≫ pullback.fst A.total.hom c.left :=
    pullbackLeftPullbackSndIso_hom_fst A.total.hom c.left x.left
  have heSnd : d.inv.left ≫ pullback.snd A.total.hom (x.left ≫ c.left) =
      i.hom.left ≫ pullback.snd A.total.hom (x.left ≫ c.left) :=
    (Over.w d.inv).trans (Over.w i.hom).symm
  have hdi : d.inv = i.hom :=
    Over.OverMorphism.ext (pullback.hom_ext (heFst.trans hiFst.symm) heSnd)
  have : IsMonHom i.hom := hi
  have h1 : (1 : ComplexPoint (b1_complexFiber (S := M') (b1_baseChange A c.left) x).total) ≫
      d.inv = 1 := by
    rw [hdi]
    exact MonObj.one_comp i.hom
  have hk : (pullbackClassifyingFibreIso c A (x ≫ c) x rfl e).hom = d.inv ≫ e.hom := by
    simp [pullbackClassifyingFibreIso, d]
  change CategoryStruct.comp (1 : ComplexPoint _) _ = 1
  rw [hk, ← Category.assoc, h1]
  exact he

set_option maxHeartbeats 400000 in
/-- Proofs for L1.0(c): the comparison `K.paperIso` is a homomorphism of group objects. Source: G34
v1.5, proof of Theorem `thm:transfer`, TeX 371 (checked against source); Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), §1.2 (citation not checked against the text). -/
theorem paperIso_isMonHom_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) (m : B) :
    IsMonHom (K.paperIso D hn hc m).hom := by
  let V := (F).univ m
  let e := K.paperIso D hn hc m
  have : IsIntegral V.X.left := V.integral
  have : Smooth V.X.hom := V.smooth
  have : IsProjective V.X.hom := V.projective
  let e' := (Over.forget CSpec).mapIso e
  have : IsIso e.hom.left := e'.isIso_hom
  have : IsIso e.inv.left := e'.isIso_inv
  have : IsIntegral (paperFibre K D hn (K.paperPoint D hc m)).left := IsIntegral.of_isIso e.inv.left
  have : Smooth (paperFibre K D hn (K.paperPoint D hc m)).hom := by
    rw [← Over.w e.hom]
    infer_instance
  have : IsProjective (paperFibre K D hn (K.paperPoint D hc m)).hom := by
    rw [← Over.w e.hom]
    exact s2_projective_precomp_iso e.hom.left V.X.hom
  refine G34PaperModuliU4cPointed.isMonHom_of_pointed e.hom ?_
  let P : PolarisedAbelianScheme.Satisfying 8 (G34PaperModuliA2W.g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally G34PaperModuliA2W.g34Delta) ℂ :=
    ⟨(D.obj m).toPolarisedAbelianScheme, D.thetaType m⟩
  let : GrpObj (Over.mk (D.obj m).f) := (D.obj m).L.grpObjOverMk
  have hone : (1 : ComplexPoint (Over.mk (D.obj m).f)).left = ((D.obj m).L.one (𝟙 CSpec)).1 :=
    congrArg Subtype.val ((D.obj m).L.overHomToSchemeHomOver_one (𝟙 CSpec))
  have h1fib : (1 : ComplexPoint (b1_baseChange (M.family hn) (M.pt ℂ (𝟙 _) P).1).total).left =
      η[(b1_baseChange (M.family hn) (M.pt ℂ (𝟙 _) P).1).total].left :=
    Category.id_comp _
  have ht : (1 : ComplexPoint (b1_baseChange (M.family hn) (M.pt ℂ (𝟙 _) P).1).total) ≫
      (M.testIso hn ℂ (𝟙 _) P).hom = (1 : ComplexPoint (Over.mk (D.obj m).f)) := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, hone]
    exact (congrArg (· ≫ (M.testIso hn ℂ (𝟙 _) P).hom.left) h1fib).trans
      (ordinaryTestIso_one hn M P)
  have ho : (1 : ComplexPoint (Over.mk (D.obj m).f)) ≫ (D.objIso m).hom = 1 := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, hone]
    have hz : graphPeriodPoint m 0 0 = (1 : ComplexPoint V.X) := by
      rw [graphPeriodPoint_eq_abelianLatticeLoop]
      change Additive.toMul (oneParameterSubgroup V.X (dim V.X.left) _ 0) = Additive.toMul 0
      exact congrArg Additive.toMul (map_zero _)
    have hz' := congrArg Over.Hom.left hz
    simp only [graphPeriodPoint, Complex.ofReal_zero, zero_smul] at hz'
    exact (D.zero m).trans hz'
  have hto : Point.map (D.ordinaryIso M hn m).hom 1 = 1 := by
    change (1 : ComplexPoint (b1_baseChange (M.family hn) (M.pt ℂ (𝟙 _) P).1).total) ≫
      ((M.testIso hn ℂ (𝟙 _) P).hom ≫ (D.objIso m).hom) = 1
    rw [← Category.assoc, ht]
    exact ho
  have hq : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m =
      K.paperPoint D hc m ≫ paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over :=
    congrFun (paperClassifyingMap_eq_comp_paperForget (pt := M.pt) K.ptK K.forget
      K.forget_over K.forget_point D.obj D.thetaType D.w
      (weilClassifyingMap_mem_component K.ptK D.obj D.thetaType D.w hc)) m
  have hpi : K.paperIso D hn hc m = pullbackClassifyingFibreIso
      (paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m) (K.paperPoint D hc m) hq
      (D.ordinaryIso M hn m) := rfl
  change Point.map (K.paperIso D hn hc m).hom 1 = 1
  rw [hpi]
  have key := pullbackClassifyingFibreIso_one (M := Over.mk M.πM) (M' := K.paper D)
    (X := ((F).univ m).X) (M.family hn)
    (paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over)
    (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m) (K.paperPoint D hc m) hq
    (D.ordinaryIso M hn m) hto
  exact key

/-- The marked uniformization of `Y` transported from `u` along `e`: the rank, filtration and
weight-one datum of `u`, with cover `Point.map e.hom ∘ u.cover`. As a structure literal, its rank,
filtration and cover reduce to those of `u` (composed with `Point.map e.hom`); the L1.1(a) and
L1.1(c) bodies use it. -/
private noncomputable def transportedUniformization {X Y : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) (u : MarkedUniformization X) : MarkedUniformization Y :=
  have hinv : ∀ y : ComplexPoint Y, Point.map e.hom (Point.map e.inv y) = y := fun y ↦ by
    rw [← Point.map_comp_apply, e.inv_hom_id]
    rfl
  have hhom : ∀ x : ComplexPoint X, Point.map e.inv (Point.map e.hom x) = x := fun x ↦ by
    rw [← Point.map_comp_apply, e.hom_inv_id]
    rfl
  { rank := u.rank
    filtration := u.filtration
    weightOne := u.weightOne
    cover := fun z ↦ Point.map e.hom (u.cover z)
    continuous_cover := (Point.continuous_map e.hom).comp u.continuous_cover
    surjective_cover := fun y ↦ by
      obtain ⟨z, hz⟩ := u.surjective_cover (Point.map e.inv y)
      exact ⟨z, show Point.map e.hom (u.cover z) = y by rw [hz, hinv]⟩
    fibres := fun z w ↦ by
      rw [← u.fibres z w]
      exact ⟨fun h ↦ by rw [← hhom (u.cover z), h, hhom], fun h ↦ by rw [h]⟩
    holomorphic_iff := fun U s ↦ by
      let U₀ : Opens (ComplexPoint X) :=
        ⟨Point.map e.hom ⁻¹' (U : Set (ComplexPoint Y)),
          (Point.continuous_map e.hom).isOpen_preimage _ U.isOpen⟩
      refine Iff.trans ?_ (u.holomorphic_iff U₀ (fun x ↦ s ⟨Point.map e.hom x, x.2⟩))
      refine ⟨fun hs ↦ (f4_map_isHom e.hom).2 _ U.isOpen s hs, fun hs ↦ ?_⟩
      have h1 := (f4_map_isHom e.inv).2 _ U₀.isOpen _ hs
      have hsub : (U : Set (ComplexPoint Y)) ⊆
          Point.map e.inv ⁻¹' (U₀ : Set (ComplexPoint X)) := fun y hy ↦ by
        change Point.map e.hom (Point.map e.inv y) ∈ (U : Set (ComplexPoint Y))
        rw [hinv]
        exact hy
      have h2 := anrem_isHolFun_restrict _ hsub h1
      convert h2 using 1
      funext y
      exact congrArg s (Subtype.ext (hinv y).symm) }

/-- Proofs for L1.1(a): a marked uniformization transports along an isomorphism, with a
change of lattice coordinates that sends the chosen integral basis to the chosen integral basis.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1 and
Proposition 1.1.2 (citation not checked against the text). -/
theorem exists_markedUniformization_of_iso_aux {X Y : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) (u : MarkedUniformization X) :
    ∃ (u' : MarkedUniformization Y) (ψ : (Fin u.rank → ℤ) ≃ₗ[ℤ] (Fin u'.rank → ℤ))
      (A : b5_V (Fin u.rank → ℤ) u.filtration ≃ₗ[ℂ] b5_V (Fin u'.rank → ℤ) u'.filtration),
      u'.filtration = u.filtration.map (ψ.toLinearMap.baseChange ℂ) ∧
      (∀ l, A (b5_lattice _ u.filtration l) = b5_lattice _ u'.filtration (ψ l)) ∧
      (∀ z, u'.cover (A z) = Point.map e.hom (u.cover z)) ∧
      ∃ hr : Module.finrank ℤ (Fin u.rank → ℤ) = Module.finrank ℤ (Fin u'.rank → ℤ),
        ∀ i, ψ (Module.finBasis ℤ _ i) = Module.finBasis ℤ _ (Fin.cast hr i) := by
  refine ⟨transportedUniformization e u, LinearEquiv.refl ℤ _, LinearEquiv.refl ℂ _, ?_,
    fun _ ↦ rfl, fun _ ↦ rfl, rfl, fun _ ↦ rfl⟩
  change u.filtration = u.filtration.map ((LinearEquiv.refl ℤ _).toLinearMap.baseChange ℂ)
  rw [LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id, Submodule.map_id]

/-- A complex-linear endomorphism of the tangent space that commutes with the exponential is the
identity: `L v - v` lies in the discrete period lattice and depends continuously on `v`. -/
private theorem complexExponential_linear_eq_self (X : Over CSpec) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (L : (Fin (dim X.left) → ℂ) →ₗ[ℂ] (Fin (dim X.left) → ℂ))
    (hL : ∀ v, complexExponential X (dim X.left) (L v) = complexExponential X (dim X.left) v)
    (v : Fin (dim X.left) → ℂ) : L v = v := by
  have : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  have hmem : ∀ w, L w - w ∈ complexExponentialLattice X (dim X.left) := fun w ↦ by
    change complexExponentialHom X (dim X.left) (L w - w) = 0
    rw [map_sub, sub_eq_zero]
    exact hL w
  let f : (Fin (dim X.left) → ℂ) → complexExponentialLattice X (dim X.left) :=
    fun w ↦ ⟨L w - w, hmem w⟩
  have hf : Continuous f := (L.continuous_of_finiteDimensional.sub continuous_id).subtype_mk _
  have h := congrArg Subtype.val (hf.isConst_of_preconnectedSpace v 0)
  simp only [f, map_zero, sub_zero] at h
  exact sub_eq_zero.mp h

/-- Proofs for L1.1(b): a group isomorphism identifies the period lattices and their loops.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and §1.2
(citation not checked against the text). -/
theorem exists_abelianPeriodLattice_equiv_of_iso_aux {X Y : Over CSpec}
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) [IsMonHom e.hom] :
    ∃ φ : abelianPeriodLattice X ≃+ abelianPeriodLattice Y,
      ∀ l (t : UnitAddCircle),
        Point.map e.hom (abelianLatticeLoop X l t) = abelianLatticeLoop Y (φ l) t := by
  obtain ⟨A, hA⟩ := spec_abelianHom_analyticRepresentation e.hom
  obtain ⟨S, hS⟩ := spec_abelianHom_analyticRepresentation e.inv
  have hmemA : ∀ l : abelianPeriodLattice X, A l ∈ abelianPeriodLattice Y := fun l ↦ by
    have hl : complexExponential X (dim X.left) (l : Fin (dim X.left) → ℂ) = 0 := l.2
    have h0 := hA 0
    rw [map_zero, complexExponential_zero, complexExponential_zero] at h0
    change complexExponential Y (dim Y.left) (A l) = 0
    apply Additive.toMul.injective
    rw [hA, hl, ← h0]
  have hmemB : ∀ l : abelianPeriodLattice Y, S l ∈ abelianPeriodLattice X := fun l ↦ by
    have hl : complexExponential Y (dim Y.left) (l : Fin (dim Y.left) → ℂ) = 0 := l.2
    have h0 := hS 0
    rw [map_zero, complexExponential_zero, complexExponential_zero] at h0
    change complexExponential X (dim X.left) (S l) = 0
    apply Additive.toMul.injective
    rw [hS, hl, ← h0]
  have hBA : ∀ v, S (A v) = v := complexExponential_linear_eq_self X (S ∘ₗ A) fun v ↦ by
    apply Additive.toMul.injective
    change Additive.toMul (complexExponential X (dim X.left) (S (A v))) = _
    rw [hS, hA, ← Point.map_comp_apply, e.hom_inv_id]
    rfl
  have hAB : ∀ w, A (S w) = w := complexExponential_linear_eq_self Y (A ∘ₗ S) fun w ↦ by
    apply Additive.toMul.injective
    change Additive.toMul (complexExponential Y (dim Y.left) (A (S w))) = _
    rw [hA, hS, ← Point.map_comp_apply, e.inv_hom_id]
    rfl
  let φ : abelianPeriodLattice X ≃+ abelianPeriodLattice Y :=
    { toFun := fun l ↦ ⟨A l, hmemA l⟩
      invFun := fun l ↦ ⟨S l, hmemB l⟩
      left_inv := fun l ↦ Subtype.ext (hBA l)
      right_inv := fun l ↦ Subtype.ext (hAB l)
      map_add' := fun l m ↦ Subtype.ext (map_add A (l : Fin (dim X.left) → ℂ) m) }
  refine ⟨φ, fun l t ↦ ?_⟩
  induction t using QuotientAddGroup.induction_on with
  | H t =>
    change Point.map e.hom (Additive.toMul (oneParameterSubgroup X (dim X.left)
        (l : Fin (dim X.left) → ℂ) t)) =
      Additive.toMul (oneParameterSubgroup Y (dim Y.left) (A l) t)
    rw [← complexExponential_smul, ← complexExponential_smul, ← hA,
      LinearMap.map_smul_of_tower]

/-- Proofs for (c2) of the L1.1(c) split: on one variety, character-factor coordinates
move along a change of cover coordinates `A` that extends the lattice change `ψ`, to any character
`χ'` whose product with the basis semicharacter of the transported form matches that of `χ` and `Q`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and Lem. 2.4.7
(citation not checked against the text). -/
theorem hasCharacterFactorCoordinates_of_coverEquiv_aux {X : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {u₁ u₂ : MarkedUniformization X}
    (ψ : (Fin u₁.rank → ℤ) ≃ₗ[ℤ] (Fin u₂.rank → ℤ))
    (A : b5_V (Fin u₁.rank → ℤ) u₁.filtration ≃ₗ[ℂ] b5_V (Fin u₂.rank → ℤ) u₂.filtration)
    (hA : ∀ l, A (b5_lattice _ u₁.filtration l) = b5_lattice _ u₂.filtration (ψ l))
    (hcover : ∀ z, u₂.cover (A z) = u₁.cover z) {L : X.left.Modules}
    {Q : LinearMap.BilinForm ℤ (Fin u₁.rank → ℤ)} {χ : AddChar (Fin u₁.rank → ℤ) ℂ} {k : ℕ}
    (χ' : AddChar (Fin u₂.rank → ℤ) ℂ)
    (hχ : ∀ l, χ' (ψ l) * (b5_chi _ (Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) (ψ l) : ℂ) =
      χ l * (b5_chi _ Q l : ℂ))
    (h : HasCharacterFactorCoordinates X L u₁ Q χ k) :
    Nonempty (HasCharacterFactorCoordinates X L u₂
      (Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) χ' k) := by
  let Q' := Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap
  have hH := b5_H_coverEquiv ψ hA u₁.weightOne u₂.weightOne (Q := Q) (Q₂ := Q') fun m m' ↦ by
    simp only [Q', LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hfac : ∀ l z, (k • χ') (ψ l) * b5_factor _ u₂.filtration u₂.weightOne Q' (ψ l) (A z) ^ k =
      (k • χ) l * b5_factor _ u₁.filtration u₁.weightOne Q l z ^ k := fun l z ↦ by
    rw [AddChar.nsmul_apply, AddChar.nsmul_apply, ← mul_pow, ← mul_pow, b5_factor, b5_factor, ← hA,
      hH, hH, ← mul_assoc, ← mul_assoc, hχ]
  have hdom₁ {U : Opens (ComplexPoint X)} (w : u₂.domain 0 U) : A.symm w.val ∈ u₁.domain 0 U := by
    have h2 : u₂.cover (w.val + 0) ∈ U := w.2
    simpa [← hcover] using h2
  have hdom₂ {U : Opens (ComplexPoint X)} (z : u₁.domain 0 U) : A z.val ∈ u₂.domain 0 U := by
    have h1 : u₁.cover (z.val + 0) ∈ U := z.2
    simpa [hcover] using h1
  let Φ (U : Opens (ComplexPoint X)) :
      u₁.characterSectionsOn Q χ k U ≃+ u₂.characterSectionsOn Q' χ' k U :=
    { toFun := fun s ↦ ⟨fun w ↦ s.val ⟨A.symm w.val, hdom₁ w⟩,
        holomorphicOn_comp_linearEquiv A.symm hdom₁ s.property.1, fun l₂ w ↦ by
          obtain ⟨l, rfl⟩ := ψ.surjective l₂
          have hw : u₁.shift l ⟨A.symm w.val, hdom₁ w⟩ =
              ⟨A.symm (u₂.shift (ψ l) w).val, hdom₁ _⟩ := Subtype.ext (by
            simp only [MarkedUniformization.shift, map_add, ← hA, LinearEquiv.symm_apply_apply])
          change s.val ⟨A.symm (u₂.shift (ψ l) w).val, hdom₁ _⟩ = _
          rw [← hw, s.property.2, ← hfac, A.apply_symm_apply]⟩
      invFun := fun t ↦ ⟨fun z ↦ t.val ⟨A z.val, hdom₂ z⟩,
        holomorphicOn_comp_linearEquiv A hdom₂ t.property.1, fun l z ↦ by
          have hz : u₂.shift (ψ l) ⟨A z.val, hdom₂ z⟩ = ⟨A (u₁.shift l z).val, hdom₂ _⟩ :=
            Subtype.ext (by simp only [MarkedUniformization.shift, map_add, hA])
          change t.val ⟨A (u₁.shift l z).val, hdom₂ _⟩ = _
          rw [← hz, t.property.2, hfac]⟩
      left_inv := fun s ↦ Subtype.ext (funext fun z ↦
        congrArg s.val (Subtype.ext (A.symm_apply_apply z.val)))
      right_inv := fun t ↦ Subtype.ext (funext fun w ↦
        congrArg t.val (Subtype.ext (A.apply_symm_apply w.val)))
      map_add' := fun _ _ ↦ rfl }
  exact ⟨{ sections := fun U ↦ (h.sections U).trans (Φ U)
           restrict := fun {U V} hVU s z ↦ h.restrict hVU s ⟨A.symm z.val, hdom₁ z⟩
           smul := fun U g s z ↦ (h.smul U g s ⟨A.symm z.val, hdom₁ z⟩).trans (congrArg (· * _)
             (congrArg (show (f4_analytification X).atlas.holSubring
                (U : Set (ComplexPoint X)) from g).val
               (Subtype.ext (by simp only [add_zero, ← hcover, A.apply_symm_apply])))) }⟩

/-- Character-factor coordinates of `L` for `u` give character-factor coordinates of `L'` for the
transported uniformization, through the section transport of (c1): sections on `U` are those on
the preimage of `U`, and a holomorphic function `g` on `U` acts as `g ∘ Point.map e.hom`. -/
private theorem hasCharacterFactorCoordinates_transported {X Y : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) {u : MarkedUniformization X} {L : X.left.Modules} {L' : Y.left.Modules}
    (hL : Nonempty ((Scheme.Modules.pullback e.inv.left).obj L ≅ L'))
    {Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)} {χ : AddChar (Fin u.rank → ℤ) ℂ} {k : ℕ}
    (h : HasCharacterFactorCoordinates X L u Q χ k) :
    Nonempty (HasCharacterFactorCoordinates Y L' (transportedUniformization e u) Q χ k) := by
  obtain ⟨T, hres, hsmul⟩ := exists_analytifyModules_sectionsEquiv_of_iso e hL
  refine ⟨{ sections := fun U ↦ (T U).trans (h.sections (Opens.comap (Point.continuousMap e.hom) U))
            restrict := fun {U V} hVU s z ↦ ?_
            smul := fun U g s z ↦ ?_ }⟩
  · change (h.sections _ (T V _)).val z = (h.sections _ (T U s)).val ⟨z.val, _⟩
    rw [hres hVU s]
    exact h.restrict (Opens.comap_mono _ hVU) (T U s) z
  · let g₀ := (show (f4_analytification Y).atlas.holSubring (U : Set (ComplexPoint Y)) from g)
    let g' : (analyticRing X).obj.obj
        (Opposite.op (Opens.comap (Point.continuousMap e.hom) U)) :=
      ⟨fun x ↦ g₀.val ⟨Point.map e.hom x, x.2⟩, (f4_map_isHom e.hom).2 _ U.isOpen _ g₀.2⟩
    show (h.sections _ (T U (g • s))).val z = _
    rw [hsmul U g g' (fun _ ↦ rfl) s]
    exact h.smul _ g' (T U s) z

/-- Proofs for L1.1(c): character-factor coordinates transport along an isomorphism and
a compatible change of cover coordinates, to any character `χ'` whose product with the basis
semicharacter of the transported form matches that of `χ` and `Q`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Theorem 2.2.3 and
Lemma 2.4.7 (citation not checked against the text). -/
theorem hasCharacterFactorCoordinates_of_iso_aux {X Y : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) {u : MarkedUniformization X} {u' : MarkedUniformization Y}
    (ψ : (Fin u.rank → ℤ) ≃ₗ[ℤ] (Fin u'.rank → ℤ))
    (A : b5_V (Fin u.rank → ℤ) u.filtration ≃ₗ[ℂ] b5_V (Fin u'.rank → ℤ) u'.filtration)
    (hA : ∀ l, A (b5_lattice _ u.filtration l) = b5_lattice _ u'.filtration (ψ l))
    (hcover : ∀ z, u'.cover (A z) = Point.map e.hom (u.cover z))
    {L : X.left.Modules} {L' : Y.left.Modules}
    (hL : Nonempty ((Scheme.Modules.pullback e.inv.left).obj L ≅ L'))
    {Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)} {χ : AddChar (Fin u.rank → ℤ) ℂ} {k : ℕ}
    (χ' : AddChar (Fin u'.rank → ℤ) ℂ)
    (hχ : ∀ l, χ' (ψ l) * (b5_chi _ (Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) (ψ l) : ℂ) =
      χ l * (b5_chi _ Q l : ℂ))
    (h : HasCharacterFactorCoordinates X L u Q χ k) :
    Nonempty (HasCharacterFactorCoordinates Y L' u'
      (Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) χ' k) := by
  obtain ⟨hₑ⟩ := hasCharacterFactorCoordinates_transported e hL h
  exact hasCharacterFactorCoordinates_of_coverEquiv_aux (u₁ := transportedUniformization e u)
    (u₂ := u') ψ A hA hcover χ' hχ hₑ

/-- A weight-one filtration whose cover coordinates carry the graph period shifts of `m` to the
marked lattice is the image of the period filtration of `m` under the marking. -/
private theorem filtration_eq_map_of_periodShift (m : B) {r : ℕ}
    {P : Submodule ℂ (ℂ ⊗[ℤ] (Fin r → ℤ))} (hP : b2_IsWeightOne (Fin r → ℤ) P)
    (ν : Λ ≃ₗ[ℤ] (Fin r → ℤ)) (t : Cover ≃ₗ[ℂ] b5_V (Fin r → ℤ) P)
    (hrank : Module.finrank ℤ Λ = Module.finrank ℤ (Fin r → ℤ))
    (hperiod : ∀ v l, t (v + graphPeriodShift m l) = t v + b5_lattice _ P (ν l)) :
    P = (filtration m).map (ν.toLinearMap.baseChange ℂ) := by
  let F₀ : Submodule ℂ (ℂ ⊗[ℤ] Λ) := filtration m
  let f : (ℂ ⊗[ℤ] Λ) ≃ₗ[ℂ] (ℂ ⊗[ℤ] (Fin r → ℤ)) := ν.baseChange ℤ ℂ Λ (Fin r → ℤ)
  have hshift (l : Λ) : t (graphPeriodShift m l) = b5_lattice _ P (ν l) := by
    simpa only [zero_add, map_zero] using hperiod 0 l
  have hcomp (x : ℂ ⊗[ℤ] Λ) :
      t (graphQuotientCoordinates m x) = b2_coord _ (P.mkQ (f x)) := by
    induction x with
    | tmul a l =>
      have hx : a ⊗ₜ[ℤ] l = a • ((1 : ℂ) ⊗ₜ[ℤ] l) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hx]
      simp only [map_smul]
      exact congrArg (a • ·) (hshift l)
    | add x y hx hy => simp only [map_add, hx, hy]
  have hker (x : ℂ ⊗[ℤ] Λ) (hx : graphQuotientCoordinates m x = 0) : x ∈ F₀ := by
    have h := graphQuotientCoordinates_remainder_mem m x
    rw [hx, map_zero, sub_zero] at h
    exact h
  have hle : P ≤ F₀.map (f : (ℂ ⊗[ℤ] Λ) →ₗ[ℂ] (ℂ ⊗[ℤ] (Fin r → ℤ))) := by
    intro y hy
    rw [Submodule.mem_map_equiv]
    apply hker
    apply t.injective
    simp only [hcomp, LinearEquiv.apply_symm_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero P).mpr hy, map_zero]
  have h₀ := b2_two_mul_finrank F₀ (graphPolarization_weightOne m)
  have h₁ := b2_two_mul_finrank P hP
  have h₂ := Submodule.finrank_quotient_add_finrank F₀
  have h₃ := Submodule.finrank_quotient_add_finrank P
  have h₅ : Module.finrank ℂ (ℂ ⊗[ℤ] Λ) = Module.finrank ℤ Λ := Module.finrank_baseChange
  have h₆ : Module.finrank ℂ (ℂ ⊗[ℤ] (Fin r → ℤ)) = Module.finrank ℤ (Fin r → ℤ) :=
    Module.finrank_baseChange
  have h₄ := LinearEquiv.finrank_map_eq f F₀
  have heq : P = F₀.map (f : (ℂ ⊗[ℤ] Λ) →ₗ[ℂ] (ℂ ⊗[ℤ] (Fin r → ℤ))) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact heq

-- as in main's `exists_graphMarkedThetaModel_aux`.
set_option maxHeartbeats 400000 in
/-- Proofs for L1.2: the marked theta model of `exists_graphMarkedThetaModel`, with the
cover filtration equal to the period filtration of `m` in the native coordinates.
Source: G34 v1.5, §2.1 and §6 proof of the transfer theorem, TeX 149–150 and 369–371
(checked against source); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
Thm. 2.2.3, §4.1 and Cor. 4.5.3 (as checked in `G34GraphMarkedThetaModel`). -/
theorem exists_graphMarkedThetaModel_filtration_aux (m : B) :
    let c := graphCubeFrameAt m
    let p₀ : c.domain := ⟨m, c.center_mem⟩
    let J := (c.chart.2.2 p₀).choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom
    ∃ (u : MarkedUniformization X[m])
      (ν : Λ ≃ₗ[ℤ] (Fin u.rank → ℤ))
      (t : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
      (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
      (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
      (e : X[m] ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
      (b : Module.Basis (Fin (c.n + 1)) ℂ
        (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
      (hrank : Module.finrank ℤ Λ = Module.finrank ℤ (Fin u.rank → ℤ)),
      (∀ i, ν (Module.finBasis ℤ Λ i) =
        Module.finBasis ℤ (Fin u.rank → ℤ) (Fin.cast hrank i)) ∧
      (∀ l l', Q (ν l) (ν l') = E₀ l l') ∧
      (∀ v l, t (v + graphPeriodShift m l) = t v + b5_lattice _ u.filtration (ν l)) ∧
      (∀ v, u.cover (t v) = graphPoint m v) ∧
      (∀ z, Point.map e.hom (u.cover (z + 0)) = b5_thetaCover _ u.filtration u.weightOne Q hQ z) ∧
      (∀ i v, (b i).val (t v) = (c.basis p₀ i).val (graphThetaCoordinates m v)) ∧
      J = e.hom.left ≫ thetaBasisMap _ u.filtration u.weightOne Q hQ b ∧
      u.filtration = (filtration m).map (ν.toLinearMap.baseChange ℂ) := by
  intro c p₀ J
  obtain ⟨u, ν, t, Q, hQ, e, b, hrank, hν, hE, hperiod, hcover, he, hb, hJ⟩ :=
    G34GraphMarkedThetaModel.exists_graphMarkedThetaModel m
  exact ⟨u, ν, t, Q, hQ, e, b, hrank, hν, hE, hperiod, hcover, he, hb, hJ,
    filtration_eq_map_of_periodShift m u.weightOne ν t hrank hperiod⟩

/-- Proofs for L1.3 (level): the ordered level point `i` of `D` at `m` is the graph period
point at `t = 1/n` of the `i`-th basis vector.
Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 150, and proof of Theorem `thm:transfer`, TeX 371
(checked against source). -/
theorem markedFibres_level_eq_graphPeriodPoint_aux {n : ℕ} (D : MarkedFibres n) (m : B)
    (i : Fin (2 * 8)) :
    Point.map (D.objIso m).hom (Over.homMk ((D.obj m).P i).1 ((D.obj m).P i).2) =
      graphPeriodPoint m ((n : ℝ)⁻¹) (Pi.basisFun ℤ I (Fintype.equivOfCardEq (by decide) i)) := by
  have h := D.level m i
  dsimp only at h
  apply Over.OverMorphism.ext
  change ((D.obj m).P i).1 ≫ (D.objIso m).hom.left = _
  rw [h]
  simp only [graphPeriodPoint, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Proofs for L1.3 (order, first step): a homomorphism of group objects maps lattice loops to
lattice loops through a homomorphism of period lattices. Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §1.2 (citation not checked against the text). -/
theorem exists_latticeHom_of_isMonHom_aux {X Y : Over CSpec}
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsMonHom f] :
    ∃ ρ : abelianPeriodLattice X →+ abelianPeriodLattice Y,
      ∀ l (t : UnitAddCircle),
        Point.map f (abelianLatticeLoop X l t) = abelianLatticeLoop Y (ρ l) t := by
  obtain ⟨A, hA⟩ := HodgeLean.Adapters.spec_abelianHom_analyticRepresentation f
  have hmem : ∀ l : abelianPeriodLattice X,
      A (l : Fin (dim X.left) → ℂ) ∈ abelianPeriodLattice Y := by
    intro l
    have hl : complexExponential X (dim X.left) (l : Fin (dim X.left) → ℂ) = 0 := l.2
    change complexExponential Y (dim Y.left) (A (l : Fin (dim X.left) → ℂ)) = 0
    apply Additive.toMul.injective
    rw [hA, hl]
    change (1 : ComplexPoint X) ≫ f = 1
    exact MonObj.one_comp f
  refine ⟨AddMonoidHom.mk' (fun l ↦ ⟨A (l : Fin (dim X.left) → ℂ), hmem l⟩)
    (fun l l' ↦ Subtype.ext (map_add A (l : Fin (dim X.left) → ℂ) l')), fun l t ↦ ?_⟩
  induction t using QuotientAddGroup.induction_on with
  | H t =>
    change Point.map f (Additive.toMul (oneParameterSubgroup X (dim X.left)
        (l : Fin (dim X.left) → ℂ) t)) =
      Additive.toMul (oneParameterSubgroup Y (dim Y.left) (A (l : Fin (dim X.left) → ℂ)) t)
    rw [← complexExponential_smul, ← complexExponential_smul, ← hA,
      LinearMap.map_smul_of_tower]

/-- On a marked Weil torus, the degree-one generator acts on the periods of the integral marking
by precomposition with the lattice action. -/
private theorem marked_torus_period_generator (L : Type) [AddCommGroup L] [Module.Finite ℤ L]
    [Module.Free ℤ L] (V : Submodule ℂ (ℂ ⊗[ℤ] L)) (hV : b2_IsWeightOne L V)
    (E : LinearMap.BilinForm ℤ L) (hE : b2_IsRiemannForm L V E)
    (J : L →+ L) (hJ : ∀ x, J (J x) = (-3 : ℤ) • x) (hJV : V ≤ V.comap (b2_cplxMap J))
    (y : RealDefs.HQ (weil_marked_torus L V hV E hE J hJ hJV).X 1) (l : L) :
    abelianPeriodEquiv (weil_marked_torus L V hV E hE J hJ hJV).X
        ((weil_marked_torus L V hV E hE J hJ hJV).W.J y)
        (weil_marked_integralMarking L V hV E hE J hJ hJV l) =
      abelianPeriodEquiv (weil_marked_torus L V hV E hE J hJ hJV).X y
        (weil_marked_integralMarking L V hV E hE J hJ hJV (J l)) := by
  change abelianPeriodEquiv _
      (b4b_cohomologyAction L (weil_marked_torus L V hV E hE J hJ hJV).X
        (weil_marked_integralMarking L V hV E hE J hJ hJV) J y) _ = _
  simp [b4b_cohomologyAction, b4b_periodPrecomp]

/-- In the retained period model, the degree-one generator acts on the periods of the integral
marking by precomposition with `weil_period_omega`. -/
private theorem period_generator_of_model (P : B → wtr_Variety 4)
    (hP : P = weil_period_fibre 3 1 (by norm_num)) (m : B) (y : RealDefs.HQ (P m).X 1)
    (l : Λ) :
    abelianPeriodEquiv (P m).X ((P m).W.J y)
        (weilPeriodIntegralMarking 3 1 (by norm_num) P hP m l) =
      abelianPeriodEquiv (P m).X y
        (weilPeriodIntegralMarking 3 1 (by norm_num) P hP m (weil_period_omega l)) := by
  subst hP
  exact marked_torus_period_generator Λ
    (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 m))
    (weil_period_weight_one (weil_period_diag 3 1) (weil_period_normalization 3 1)
      (weil_period_normalization_ne 3 1 (by norm_num))
      (weil_period_normalization_sign 3 1 (by norm_num)) m)
    (weil_period_E (weil_period_diag 3 1))
    (weil_period_riemann (weil_period_diag 3 1) (weil_period_normalization 3 1)
      (weil_period_normalization_sign 3 1 (by norm_num)) m)
    weil_period_omega.toAddMonoidHom (fun v ↦ LinearMap.congr_fun weil_period_omega_square v)
    (fun v hv ↦ weil_period_omega_preserves _ _ ⟨v, hv, rfl⟩) y l

/-- Two lattice vectors with the same periods against every degree-one class are equal. -/
private theorem eq_of_marked_periods_eq {X : Over CSpec} [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (e : Λ ≃+ abelianPeriodLattice X) (k k' : Λ)
    (h : ∀ y : RealDefs.HQ X 1, abelianPeriodEquiv X y (e k) = abelianPeriodEquiv X y (e k')) :
    k = k' := by
  funext i
  let u : abelianPeriodLattice X →+ ℚ :=
    (Int.castAddHom ℚ).comp ((Pi.evalAddMonoidHom (fun _ : I ↦ ℤ) i).comp e.symm.toAddMonoidHom)
  have hu := h ((abelianPeriodEquiv X).symm u)
  rw [LinearEquiv.apply_symm_apply] at hu
  have hk : u (e k) = (k i : ℚ) := by simp [u]
  have hk' : u (e k') = (k' i : ℚ) := by simp [u]
  exact_mod_cast hk.symm.trans (hu.trans hk')

/-- Proofs for L1.3 (order, second step): an endomorphism of the theta fibre whose pullback
on degree one is the generator `J` acts on the graph period loops by `weil_period_omega`.
Source: G34 v1.5, Definition `def:weiltype` and §2.1, TeX 139–141 and 149–150 (checked against
source); van Geemen, LNM 1594 (1994), §5.10 (as cited in `G34OrderSignChecks`). -/
theorem graphPeriodPoint_generator_eq_omega_aux (m : B) (f : ((F).univ m).X ⟶ ((F).univ m).X)
    (hf : CupProductOfNatural.sheafPullbackLinear
      (TopCat.ofHom (Point.continuousMap f)) 1 = ((F).univ m).W.J)
    (ρ : Λ → Λ)
    (hρ : ∀ l (t : ℝ), Point.map f (graphPeriodPoint m t l) = graphPeriodPoint m t (ρ l)) :
    ∀ l, ρ l = (weil_period_omega : Λ →ₗ[ℤ] Λ) l := by
  intro l
  obtain ⟨marking, hm⟩ : ∃ e, weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
      boundary_g34_universalFamily_fibres m = e := ⟨_, rfl⟩
  have hloop : ∀ (k : Λ) (r : ℝ), graphPeriodPoint m r k =
      abelianLatticeLoop ((F).univ m).X (marking k) (r : UnitAddCircle) := by
    intro k r
    have h := graphPeriodPoint_eq_abelianLatticeLoop m r k
    dsimp only at h
    rw [hm] at h
    exact h
  have hcomp : (Point.continuousMap f).comp
      (abelianLatticeLoop ((F).univ m).X (marking l)) =
        abelianLatticeLoop ((F).univ m).X (marking (ρ l)) := by
    refine ContinuousMap.ext fun t ↦ ?_
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact (congrArg (Point.map f) (hloop l r)).symm.trans ((hρ l r).trans (hloop (ρ l) r))
  apply eq_of_marked_periods_eq marking
  intro y
  have hX : ∀ (x : RealDefs.HQ ((F).univ m).X 1) (k : abelianPeriodLattice ((F).univ m).X),
      abelianPeriodEquiv ((F).univ m).X x k = abelianPeriod ((F).univ m).X x k :=
    Classical.choose_spec (spec_abelianPeriod_equiv _)
  have hpull := RelativeTorusNormalizedProductProofs.period_eq_of_comp_latticeLoop
    (Point.continuousMap f) y (marking l) (marking (ρ l)) hcomp
  have hJ := period_generator_of_model (F).univ boundary_g34_universalFamily_fibres m y l
  rw [hm] at hJ
  calc abelianPeriodEquiv ((F).univ m).X y (marking (ρ l))
      = abelianPeriod ((F).univ m).X y (marking (ρ l)) := hX _ _
    _ = abelianPeriod ((F).univ m).X (HodgeLean.Topology.RationalSheafComparison.sheafPullback
          (TopCat.ofHom (Point.continuousMap f)) 1 y) (marking l) := hpull.symm
    _ = abelianPeriod ((F).univ m).X (((F).univ m).W.J y) (marking l) :=
      congrArg (fun z ↦ abelianPeriod ((F).univ m).X z (marking l))
        ((CupProductOfNatural.sheafPullbackLinear_apply _ 1 y).symm.trans
          (LinearMap.congr_fun hf y))
    _ = abelianPeriodEquiv ((F).univ m).X (((F).univ m).W.J y) (marking l) := (hX _ _).symm
    _ = _ := hJ

/-- Proofs for L1.4 (cubic): on the marked theta model, the retained line of `D` at `m`
has Appell–Humbert coordinates for `3 • Q` and the translation character at `0`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and
Lem. 2.4.7, and G34 v1.5, §2.1, TeX 149–150 (as checked in `G34CubicLineAppellHumbert`). -/
theorem graphMarkedThetaModel_cubicLine_aux {n : ℕ} (D : MarkedFibres n) (m : B)
    (u : MarkedUniformization X[m]) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (e : X[m] ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    (b : Module.Basis (Fin ((graphCubeFrameAt m).n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    (he : ∀ z, Point.map e.hom (u.cover (z + 0)) =
      b5_thetaCover _ u.filtration u.weightOne Q hQ z)
    (hJ : ((graphCubeFrameAt m).chart.2.2 ⟨m, (graphCubeFrameAt m).center_mem⟩).choose ≫
        (ProjSpace.projectiveSpaceIso ℂ (graphCubeFrameAt m).n).hom =
      e.hom.left ≫ thetaBasisMap _ u.filtration u.weightOne Q hQ b) :
    let χ := -b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne (3 • Q) 1 0
    let Lm := (Scheme.Modules.pullback (D.objIso m).inv.left).obj (D.obj m).pol
    b2_IsRiemannForm _ u.filtration (3 • Q) ∧ (∀ l, ‖χ l‖ = 1) ∧
      Nonempty (HasCharacterFactorCoordinates X[m] Lm u (3 • Q) χ 1) := by
  obtain ⟨P, hP, -⟩ := G34ReferenceThetaFactor.exists_graphFramePullbackPresentation m
  have hTheta := hP.trans hJ
  have hRef : G34ReferenceThetaFactor.ReferenceThetaFactorIdentification m u Q hQ 0 e b P :=
    ⟨he, hTheta, referenceFactorCoordinates_of_thetaPresentation X[m] u Q hQ 0 e b P he hTheta⟩
  exact G34ReferenceThetaFactor.g34_cubicLine_fibreAppellHumbert D m u Q hQ 0 e b P hRef
    (by obtain ⟨i⟩ := D.cubic m; exact ⟨i.symm⟩)

/-- Proofs for L1.4 (refinement): for coordinates `ν` sending the chosen integral basis to
the chosen integral basis, the translation character at `0` times the basis semicharacter of
`3 • Q` is the sign of the retained refinement.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.2 and Theorem 2.2.3
(citation not checked against the text); G34 v1.5, §2.1, TeX 149–150 (checked against source). -/
theorem graphMarkedThetaModel_refinement_aux (m : B) (u : MarkedUniformization X[m])
    (ν : Λ ≃ₗ[ℤ] (Fin u.rank → ℤ))
    (hrank : Module.finrank ℤ Λ = Module.finrank ℤ (Fin u.rank → ℤ))
    (hν : ∀ i, ν (Module.finBasis ℤ Λ i) = Module.finBasis ℤ (Fin u.rank → ℤ) (Fin.cast hrank i))
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hpol : ∀ l l', Q (ν l) (ν l') = E₀ l l') :
    let χ := -b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne (3 • Q) 1 0
    ∀ l, χ (ν l) * (b5_chi _ (3 • Q) (ν l) : ℂ) = if lineRefinement l = 0 then 1 else -1 := by
  intro χ l
  have hχ : χ (ν l) = 1 := by
    simp [χ, b52_translationCharacter, b5_H]
  have hr3 : b5_refinement (Fin u.rank → ℤ) (3 • Q) (ν l) =
      3 * b5_refinement (Fin u.rank → ℤ) Q (ν l) := by
    unfold b5_refinement
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul]
      push_cast
      ring
    · ring
  have hb : (Module.finBasis ℤ Λ).map ν =
      (Module.finBasis ℤ (Fin u.rank → ℤ)).reindex (finCongr hrank).symm := by
    ext i
    simp [hν]
  have hrep : ∀ i, (Module.finBasis ℤ (Fin u.rank → ℤ)).repr (ν l) (Fin.cast hrank i) =
      (Module.finBasis ℤ Λ).repr l i := by
    intro i
    have h := congrArg (fun b : Module.Basis _ ℤ (Fin u.rank → ℤ) ↦ b.repr (ν l) i) hb
    simpa [Module.Basis.map_repr, Module.Basis.repr_reindex_apply] using h.symm
  have hrQ : b5_refinement Λ E₀ l = b5_refinement (Fin u.rank → ℤ) Q (ν l) := by
    unfold b5_refinement
    refine Fintype.sum_equiv (finCongr hrank) _ _ fun i ↦ ?_
    refine Fintype.sum_equiv (finCongr hrank) _ _ fun j ↦ ?_
    simp only [finCongr_apply, Fin.cast_lt_cast, hrep, ← hν, hpol]
  have hpar : lineRefinement l = 0 ↔ (2 : ℤ) ∣ b5_refinement Λ E₀ l := by
    unfold lineRefinement
    exact_mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd _ 2
  rw [hχ, one_mul, b5_chi, Circle.coe_exp, hr3, ← hrQ]
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (b5_refinement Λ E₀ l)
  · rw [ite_eq_left (hpar.2 ⟨k, hk⟩), hk]
    have h : ((Real.pi * ((3 * (2 * k) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
        ((3 * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  · rw [ite_eq_right (fun h ↦ by rw [hpar, hk] at h; omega), hk]
    have h : ((Real.pi * ((3 * (2 * k + 1)) : ℤ) : ℝ) : ℂ) * Complex.I =
        ((3 * k + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-! ## Steps of L2 -/

/-- A linear map of covers that carries lattice vectors to lattice vectors respects the fibres
of the two covers. -/
private theorem cover_map_eq_of_cover_eq {X Y : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (u : MarkedUniformization X) (u' : MarkedUniformization Y)
    (A : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u'.rank → ℤ) u'.filtration)
    (ψ : (Fin u.rank → ℤ) → (Fin u'.rank → ℤ))
    (hA : ∀ l, A (b5_lattice _ u.filtration l) = b5_lattice _ u'.filtration (ψ l))
    {w z : b5_V (Fin u.rank → ℤ) u.filtration} (h : u.cover w = u.cover z) :
    u'.cover (A w) = u'.cover (A z) := by
  obtain ⟨l, rfl⟩ := (u.fibres w z).mp h
  exact (u'.fibres (A w) _).mpr ⟨ψ l, by rw [map_add, hA]⟩

/-- A map of complex points that a complex-linear map of covers lifts is holomorphic. -/
private theorem contMDiff_of_cover_linear {X Y : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (u : MarkedUniformization X) (u' : MarkedUniformization Y)
    (A : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u'.rank → ℤ) u'.filtration)
    (Φ : ComplexPoint X → ComplexPoint Y) (hΦ : ∀ z, Φ (u.cover z) = u'.cover (A z)) :
    ContMDiff (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ))
      (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ)) ω Φ := by
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  have hAd : Differentiable ℂ A := (LinearMap.toContinuousLinearMap A).differentiable
  have hcont : Continuous Φ := by
    refine ((MarkedUniformization.isOpenMap_cover u).isQuotientMap u.continuous_cover
      u.surjective_cover).continuous_iff.mpr ?_
    have hfun : Φ ∘ u.cover = u'.cover ∘ A := funext hΦ
    rw [hfun]
    exact u'.continuous_cover.comp hAc
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨hcont.continuousAt, ?_⟩
  rw [contMDiffAt_pi_module_iff]
  intro i
  let S : Set (ComplexPoint Y) := (chartAt (Fin (dim Y.left) → ℂ) (Φ x)).source
  have hS : IsOpen S := (chartAt (Fin (dim Y.left) → ℂ) (Φ x)).open_source
  let c : ComplexPoint Y → ℂ := fun y ↦
    extChartAt (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ)) (Φ x) y i
  have hext : ContMDiffOn (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ))
      𝓘(ℂ, Fin (dim Y.left) → ℂ) ω
      (extChartAt (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ)) (Φ x)) S :=
    contMDiffOn_extChartAt
  have hcY : ContMDiffOn (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ)) 𝓘(ℂ, ℂ) ω c S :=
    contMDiffOn_pi_module_iff.mp hext i
  have hholY := (f4_isHolFun_iff_contMDiffOn Y (dim Y.left) c hS).mpr hcY
  obtain ⟨G, hG, hGc⟩ := (u'.holomorphic_iff ⟨S, hS⟩ (fun y ↦ c y)).mp hholY
  let W : Set (ComplexPoint X) := Φ ⁻¹' S
  have hW : IsOpen W := hS.preimage hcont
  have hxW : x ∈ W := mem_chart_source (Fin (dim Y.left) → ℂ) (Φ x)
  have hmaps (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : u.cover z ∈ W) :
      u'.cover (A z) ∈ S := by
    rw [← hΦ]
    exact hz
  have hholX : (f4_analytification X).IsHolFun (fun p : (⟨W, hW⟩ : Opens _) ↦ c (Φ p)) := by
    refine (u.holomorphic_iff ⟨W, hW⟩ (fun p ↦ c (Φ p))).mpr
      ⟨G ∘ A, hG.comp hAd.differentiableOn (fun z hz ↦ hmaps z hz), fun z ↦ ?_⟩
    change c (Φ (u.cover z)) = G (A z)
    rw [hΦ]
    exact hGc ⟨A z, hmaps z z.2⟩
  exact ((f4_isHolFun_iff_contMDiffOn X (dim X.left) (fun p ↦ c (Φ p)) hW).mp
    hholX).contMDiffAt (hW.mem_nhds hxW)

/-- Proofs for L2.1: a change of lattice coordinates carrying one cover filtration to the
other gives a biholomorphic bijection of complex points compatible with the covers.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Proposition 1.2.1
(citation not checked against the text). -/
theorem exists_coverEquiv_of_filtration_map_aux {X Y : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (u : MarkedUniformization X) (u' : MarkedUniformization Y)
    (φ : (Fin u.rank → ℤ) ≃ₗ[ℤ] (Fin u'.rank → ℤ))
    (hφ : u'.filtration = u.filtration.map (φ.toLinearMap.baseChange ℂ)) :
    ∃ (A : b5_V (Fin u.rank → ℤ) u.filtration ≃ₗ[ℂ] b5_V (Fin u'.rank → ℤ) u'.filtration)
      (Φ : ComplexPoint X ≃ ComplexPoint Y),
      (∀ l, A (b5_lattice _ u.filtration l) = b5_lattice _ u'.filtration (φ l)) ∧
      (∀ z, Φ (u.cover z) = u'.cover (A z)) ∧
      ContMDiff (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ))
        (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ)) ω Φ ∧
      ContMDiff (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ))
        (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ)) ω Φ.symm := by
  let Q : ((ℂ ⊗[ℤ] (Fin u.rank → ℤ)) ⧸ u.filtration) ≃ₗ[ℂ]
      ((ℂ ⊗[ℤ] (Fin u'.rank → ℤ)) ⧸ u'.filtration) :=
    Submodule.Quotient.equiv u.filtration u'.filtration (φ.baseChange ℤ ℂ _ _) hφ.symm
  let A : b5_V (Fin u.rank → ℤ) u.filtration ≃ₗ[ℂ] b5_V (Fin u'.rank → ℤ) u'.filtration :=
    ((b2_coord _).symm.trans Q).trans (b2_coord _)
  have hA : ∀ l, A (b5_lattice _ u.filtration l) = b5_lattice _ u'.filtration (φ l) := by
    intro l
    change b2_coord _ (Q ((b2_coord _).symm (b2_coord _ (u.filtration.mkQ
      (b2_incl _ l))))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hAs : ∀ l, A.symm (b5_lattice _ u'.filtration l) = b5_lattice _ u.filtration (φ.symm l) := by
    intro l
    rw [LinearEquiv.symm_apply_eq, hA, LinearEquiv.apply_symm_apply]
  let Φf : ComplexPoint X → ComplexPoint Y := fun p ↦ u'.cover (A (u.surjective_cover p).choose)
  let Φg : ComplexPoint Y → ComplexPoint X := fun q ↦
    u.cover (A.symm (u'.surjective_cover q).choose)
  have hf (z : b5_V (Fin u.rank → ℤ) u.filtration) : Φf (u.cover z) = u'.cover (A z) :=
    cover_map_eq_of_cover_eq u u' A.toLinearMap φ hA
      (u.surjective_cover (u.cover z)).choose_spec
  have hg (z : b5_V (Fin u'.rank → ℤ) u'.filtration) : Φg (u'.cover z) = u.cover (A.symm z) :=
    cover_map_eq_of_cover_eq u' u A.symm.toLinearMap φ.symm hAs
      (u'.surjective_cover (u'.cover z)).choose_spec
  let Φ : ComplexPoint X ≃ ComplexPoint Y :=
    { toFun := Φf
      invFun := Φg
      left_inv := fun p ↦ by
        obtain ⟨z, rfl⟩ := u.surjective_cover p
        rw [hf, hg, LinearEquiv.symm_apply_apply]
      right_inv := fun q ↦ by
        obtain ⟨z, rfl⟩ := u'.surjective_cover q
        rw [hg, hf, LinearEquiv.apply_symm_apply] }
  exact ⟨A, Φ, hA, hf, contMDiff_of_cover_linear u u' A.toLinearMap Φ hf,
    contMDiff_of_cover_linear u' u A.symm.toLinearMap Φ.symm hg⟩

/-- Proofs for L2.3(a): a pointed isomorphism carrying level points to level points and the
polarization to the polarization locally on the base is a local pullback morphism. Source: Mumford,
*Abelian Varieties* (1970), §4, Corollary 1 (rigidity; citation not checked against the text); G34
v1.5, §2.1 `subsec:moduli`, TeX 148–150 (checked against source). -/
theorem isLocalPullbackHom_of_pointed_aux {g d n : ℕ} {X X' : PolarisedAbelianScheme g d n ℂ}
    (e : Over.mk X.f ≅ Over.mk X'.f)
    (h1 : (X.L.one (𝟙 _)).1 ≫ e.hom.left = (X'.L.one (𝟙 _)).1)
    (hP : ∀ i, (X.P i).1 ≫ e.hom.left = (X'.P i).1)
    (hpol : Polarisation.LocIsoOnBase X.f ((Scheme.Modules.pullback e.hom.left).obj X'.pol) X.pol) :
    SatisfyingUniversalFamily.IsLocalPullbackHom (𝟙 _) X' X e.hom.left := by
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  have hw : e.hom.left ≫ X'.f = X.f := Over.w e.hom
  let φ : NeronModelInfra.SchemeHomOver X.f X'.f := ⟨e.hom.left, hw⟩
  have hφ : NeronModelInfra.schemeHomOverComp (X.L.one (𝟙 _)) φ = X'.L.one (𝟙 _) :=
    Subtype.ext h1
  refine ⟨IsPullback.of_horiz_isIso ⟨hw.trans (Category.comp_id _).symm⟩, ?_,
    fun i ↦ (hP i).trans (Category.id_comp _).symm, hpol⟩
  intro T t x y
  refine (congrArg Subtype.val
    (X.bundle.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one
      X'.bundle X.L X'.L φ hφ t x y)).trans ?_
  exact SatisfyingUniversalFamily.mul_val_congr X'.L (Category.comp_id t).symm _ _ _ _ rfl rfl

/-- Proofs for L2.3(b), first step: two homomorphisms of group objects that agree on every lattice
loop agree on complex points. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
§1.1 (citation not checked against the text). -/
theorem point_map_eq_of_latticeLoops_aux {X Y : Over CSpec}
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] [GrpObj Y]
    (f g : X ⟶ Y) [IsMonHom f] [IsMonHom g]
    (h : ∀ l (t : UnitAddCircle),
      Point.map f (abelianLatticeLoop X l t) = Point.map g (abelianLatticeLoop X l t)) :
    Point.map f = Point.map g := by
  have : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  have hmul (φ : X ⟶ Y) [IsMonHom φ] (p q : ComplexPoint X) :
      Point.map φ (p * q) = Point.map φ p * Point.map φ q := by
    change (p * q) ≫ φ = (p ≫ φ) * (q ≫ φ)
    exact MonObj.mul_comp p q φ
  have hone (φ : X ⟶ Y) [IsMonHom φ] : Point.map φ (1 : ComplexPoint X) = 1 := by
    change (1 : ComplexPoint X) ≫ φ = 1
    exact MonObj.one_comp φ
  have key : ∀ v ∈ Submodule.span ℝ
      (complexExponentialLattice X (dim X.left) : Set (Fin (dim X.left) → ℂ)), ∀ r : ℝ,
      Point.map f (complexExponential X (dim X.left) (r • v)).toMul =
        Point.map g (complexExponential X (dim X.left) (r • v)).toMul := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      intro r
      rw [complexExponential_smul]
      exact h ⟨v, hv⟩ (r : UnitAddCircle)
    | zero =>
      intro r
      rw [smul_zero, complexExponential_zero, toMul_zero, hone f, hone g]
    | add v w _ _ hv hw =>
      intro r
      rw [smul_add, show complexExponential X (dim X.left) (r • v + r • w) =
          complexExponential X (dim X.left) (r • v) + complexExponential X (dim X.left) (r • w)
          from (complexExponentialHom X (dim X.left)).map_add _ _,
        toMul_add, hmul f, hmul g, hv r, hw r]
    | smul c v _ hv =>
      intro r
      rw [smul_smul]
      exact hv (r * c)
  funext p
  obtain ⟨v, hv⟩ := surjective_complexExponential X (dim X.left) (Additive.ofMul p)
  have hp : (complexExponential X (dim X.left) ((1 : ℝ) • v)).toMul = p := by
    simpa only [one_smul, toMul_ofMul] using congrArg Additive.toMul hv
  rw [← hp]
  exact key v (Submodule.eq_top_iff'.mp
    (isZLattice_complexExponentialLattice X (dim X.left)).span_top v) 1

/-- Proofs for L2.3(b), second step: a pointed isomorphism commuting with the generator
`⟨0, 1⟩` on complex points intertwines the two actions of `O`.
Source: G34 v1.5, Definition `def:weiltype`, TeX 139–141 (checked against source); Mumford,
*Abelian Varieties* (1970), §4, Corollary 1 (rigidity; citation not checked against the text). -/
theorem weilAct_comm_of_generator_aux {sig g d n : ℕ} {star : O → O}
    {X X' : PolarisedAbelianScheme g d n ℂ}
    (w : WeilStructure O star sig X) (w' : WeilStructure O star sig X')
    (e : Over.mk X.f ≅ Over.mk X'.f)
    (h1 : (X.L.one (𝟙 _)).1 ≫ e.hom.left = (X'.L.one (𝟙 _)).1)
    (hgen : ∀ p : ComplexPoint (Over.mk X.f),
      Point.map ((Over.homMk (w.act ⟨0, 1⟩) (w.act_over ⟨0, 1⟩) : Over.mk X.f ⟶ Over.mk X.f) ≫
          e.hom) p =
        Point.map (e.hom ≫
          (Over.homMk (w'.act ⟨0, 1⟩) (w'.act_over ⟨0, 1⟩) : Over.mk X'.f ⟶ Over.mk X'.f)) p) :
    ∀ x : O, w.act x ≫ e.hom.left = e.hom.left ≫ w'.act x := by
  -- The generator: equality on complex points of a reduced source.
  have : Smooth X.f := X.bundle.smooth
  have : IsProper X'.f := X'.bundle.proper
  have : IsReduced (Over.mk X.f).left := isReduced_of_smooth_of_field (K := ℂ) X.f
  have : LocallyOfFiniteType (Over.mk X.f).hom := (inferInstance : LocallyOfFiniteType X.f)
  have : IsSeparated (Over.mk X'.f).hom := (inferInstance : IsSeparated X'.f)
  have hω : w.act QuadraticAlgebra.omega ≫ e.hom.left =
      e.hom.left ≫ w'.act QuadraticAlgebra.omega :=
    congrArg (fun φ : Over.mk X.f ⟶ Over.mk X'.f ↦ φ.left)
      (HodgeLean.Foundations.Curves.complexPoint_hom_ext hgen)
  -- Additivity: rigidity makes the pointed isomorphism a homomorphism on points.
  have hw : e.hom.left ≫ X'.f = X.f := Over.w e.hom
  let φ : NeronModelInfra.SchemeHomOver X.f X'.f := ⟨e.hom.left, hw⟩
  have hφ : NeronModelInfra.schemeHomOverComp (X.L.one (𝟙 _)) φ = X'.L.one (𝟙 _) :=
    Subtype.ext h1
  let Q : NeronModelInfra.SchemeHomOver X.f X.f := ⟨𝟙 X.A, Category.id_comp _⟩
  have hadd : ∀ x y : O, w.act x ≫ e.hom.left = e.hom.left ≫ w'.act x →
      w.act y ≫ e.hom.left = e.hom.left ≫ w'.act y →
      w.act (x + y) ≫ e.hom.left = e.hom.left ≫ w'.act (x + y) := by
    intro x y hx hy
    have hL := congrArg
      (fun R : NeronModelInfra.SchemeHomOver X.f X.f ↦ (NeronModelInfra.schemeHomOverComp R φ).1)
      (w.act_add x y X.f Q)
    rw [X.bundle.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one X'.bundle X.L X'.L
      φ hφ] at hL
    have hR := congrArg Subtype.val (w'.act_add x y X.f φ)
    calc w.act (x + y) ≫ e.hom.left = (𝟙 X.A ≫ w.act (x + y)) ≫ e.hom.left := by
          rw [Category.id_comp]
      _ = e.hom.left ≫ w'.act (x + y) :=
        hL.trans ((SatisfyingUniversalFamily.mul_val_congr X'.L rfl _ _ _ _
          (by
            change (𝟙 X.A ≫ w.act x) ≫ e.hom.left = e.hom.left ≫ w'.act x
            rw [Category.id_comp]
            exact hx)
          (by
            change (𝟙 X.A ≫ w.act y) ≫ e.hom.left = e.hom.left ≫ w'.act y
            rw [Category.id_comp]
            exact hy)).trans hR.symm)
  -- Multiplicativity and the unit.
  have hmul : ∀ x y : O, w.act x ≫ e.hom.left = e.hom.left ≫ w'.act x →
      w.act y ≫ e.hom.left = e.hom.left ≫ w'.act y →
      w.act (x * y) ≫ e.hom.left = e.hom.left ≫ w'.act (x * y) := by
    intro x y hx hy
    rw [w.act_mul, w'.act_mul, Category.assoc, hx, reassoc_of% hy]
  have hone : w.act 1 ≫ e.hom.left = e.hom.left ≫ w'.act 1 := by
    rw [w.act_one, w'.act_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  -- `-1 = 1 + 1 + ω²` in `ℤ[√-3]`, so the commuting elements form a subring.
  have hm1 : w.act (-1) ≫ e.hom.left = e.hom.left ≫ w'.act (-1) := by
    have h : (-1 : O) = 1 + 1 + QuadraticAlgebra.omega * QuadraticAlgebra.omega := by
      rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
      ext <;> norm_num
    rw [h]
    exact hadd _ _ (hadd _ _ hone hone) (hmul _ _ hω hω)
  let C : Subring O :=
    { carrier := {x | w.act x ≫ e.hom.left = e.hom.left ≫ w'.act x}
      mul_mem' := fun {x y} hx hy ↦ hmul x y hx hy
      one_mem' := hone
      add_mem' := fun {x y} hx hy ↦ hadd x y hx hy
      zero_mem' := by
        have h := hadd 1 (-1) hone hm1
        rwa [add_neg_cancel] at h
      neg_mem' := fun {x} hx ↦ by
        change w.act (-x) ≫ e.hom.left = e.hom.left ≫ w'.act (-x)
        rw [neg_eq_neg_one_mul x]
        exact hmul _ _ hm1 hx }
  intro x
  have hdec : x = (x.re : O) + (x.im : O) * QuadraticAlgebra.omega := by
    ext <;> simp
  have hx : x ∈ C := by
    rw [hdec]
    exact C.add_mem (intCast_mem C _) (C.mul_mem (intCast_mem C _) hω)
  exact hx

/-- Proofs for L2.3(c), Appell–Humbert uniqueness: two lines with character-factor
coordinates for the same uniformization, form, character and power have isomorphic
analytifications.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Theorem 2.2.3
(citation not checked against the text). -/
theorem nonempty_analyticIso_of_characterFactorCoordinates_aux {X : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {L L' : X.left.Modules} {u : MarkedUniformization X}
    {Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)} {χ : AddChar (Fin u.rank → ℤ) ℂ} {k : ℕ}
    (h : HasCharacterFactorCoordinates X L u Q χ k)
    (h' : HasCharacterFactorCoordinates X L' u Q χ k) :
    Nonempty ((analytifyModules X).obj L ≅ (analytifyModules X).obj L') := by
  let A := (analytifyModules X).obj L
  let A' := (analytifyModules X).obj L'
  let e : ∀ U : Opens (ComplexPoint X),
      A.val.obj (Opposite.op U) ≃+ A'.val.obj (Opposite.op U) :=
    fun U ↦ (h.sections U).trans (h'.sections U).symm
  have he : ∀ U s, h'.sections U (e U s) = h.sections U s := fun U s ↦
    AddEquiv.apply_symm_apply _ _
  have hsmul : ∀ (U : Opens (ComplexPoint X)) (g : (analyticRing X).obj.obj (Opposite.op U))
      (s : A.val.obj (Opposite.op U)), e U (g • s) = g • e U s := by
    intro U g s
    apply (h'.sections U).injective
    apply Subtype.ext
    funext z
    rw [he, h.smul, h'.smul, he]
  have hres : ∀ {U V : Opens (ComplexPoint X)} (f : Opposite.op U ⟶ Opposite.op V)
      (s : A.val.obj (Opposite.op U)), e V (A.val.map f s) = A'.val.map f (e U s) := by
    intro U V f s
    have hle : V ≤ U := leOfHom f.unop
    apply (h'.sections V).injective
    apply Subtype.ext
    funext z
    exact (congrFun (congrArg Subtype.val (he V _)) z).trans ((h.restrict hle s z).trans
      ((congrFun (congrArg Subtype.val (he U s)) _).symm.trans (h'.restrict hle (e U s) z).symm))
  refine ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ LinearEquiv.toModuleIso
      { e U.unop with map_smul' := hsmul U.unop }) ?_)⟩
  rintro ⟨U⟩ ⟨V⟩ f
  ext s
  exact hres f s

/-- Proofs for L2.3(c), GAGA: an isomorphism of analytified lines gives isomorphic lines locally on
the base. Source: Serre, GAGA, Ann. Inst. Fourier 6 (1956), §3, Théorème 3 (citation not checked
against the text), through `exists_algebraicLineIso_of_analyticIso` and
`gagaLineGlobalSectionSurjectivity`. -/
theorem locIsoOnBase_of_analyticIso_aux (X : Over CSpec)
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (L L' : Line X.left)
    (e : (analytifyModules X).obj L.module ≅ (analytifyModules X).obj L'.module) :
    Polarisation.LocIsoOnBase X.hom L.module L'.module := by
  obtain ⟨f, -⟩ := Library.Analytic.exists_algebraicLineIso_of_analyticIso
    Library.Analytic.GAGALineCompletion.gagaLineGlobalSectionSurjectivity X L L' e
  exact fun _ ↦ ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso f⟩⟩

/-! ## Steps of L3 -/

/-- On a complex manifold, a continuous root of a monic polynomial whose coefficients are
holomorphic is holomorphic: in each chart this is L3.2a, followed by Osgood's lemma. -/
private theorem manifold_isHolFun_of_monic_root
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace V Z] [IsManifold 𝓘(ℂ, V) ω Z]
    [T2Space Z] [SecondCountableTopology Z]
    {W : Set Z} (hW : IsOpen W) {d : ℕ} (a : Fin d → W → ℂ)
    (ha : ∀ l, (an_manifoldSpace V Z).IsHolFun (a l))
    (g : W → ℂ) (hg : Continuous g)
    (hroot : ∀ y, g y ^ d + ∑ l : Fin d, a l y * g y ^ (l : ℕ) = 0) :
    (an_manifoldSpace V Z).IsHolFun g := by
  classical
  intro x i hxi
  choose N hN hxN G hG heq using fun l ↦ ha l x i hxi
  let e := chartAt (M := Z) V i
  let φ := an_coord V
  let g' : Z → ℂ := fun z ↦ if h : z ∈ W then g ⟨z, h⟩ else 0
  have hg' : ContinuousOn g' W := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hg using 1
    funext z
    exact dite_eq_left z.2
  let Wn : Set Z := W ∩ ⋂ l, N l
  have hWn : IsOpen Wn := hW.inter (isOpen_iInter_of_finite hN)
  let T : Set (Fin (Module.finrank ℂ V) → ℂ) :=
    φ.symm ⁻¹' (e.target ∩ e.symm ⁻¹' Wn) ∩ ⋂ l, {v | AnalyticAt ℂ (G l) v}
  have hT : IsOpen T :=
    ((e.isOpen_inter_preimage_symm hWn).preimage φ.symm.continuous).inter
      (isOpen_iInter_of_finite fun l ↦ isOpen_analyticAt ℂ (G l))
  let H : (Fin (Module.finrank ℂ V) → ℂ) → ℂ := fun v ↦ g' (e.symm (φ.symm v))
  have hHd : DifferentiableOn ℂ H T := by
    refine Library.Analytic.MonicRootHolomorphic.differentiableOn_of_continuousOn_monic_root hT G
      (fun l v hv ↦ (AnalyticAt.differentiableAt (Set.mem_iInter.1 hv.2 l)).differentiableWithinAt) H
      (hg'.comp (e.continuousOn_symm.comp φ.symm.continuous.continuousOn fun v hv ↦ hv.1.1)
        fun v hv ↦ hv.1.2.1) ?_
    intro v hv
    have hyW : e.symm (φ.symm v) ∈ W := hv.1.2.1
    have hys : e.symm (φ.symm v) ∈ e.source := e.map_target hv.1.1
    have hyv : φ (e (e.symm (φ.symm v))) = v := by
      rw [e.right_inv hv.1.1, φ.apply_symm_apply]
    have hGl : ∀ l, G l v = a l ⟨_, hyW⟩ := by
      intro l
      have h := heq l ⟨_, hyW⟩ ⟨Set.mem_iInter.1 hv.1.2.2 l, hys⟩
      exact (congrArg (G l) hyv).symm.trans h.symm
    have hH : H v = g ⟨_, hyW⟩ := dite_eq_left hyW
    simp only [hH, hGl]
    exact hroot _
  have hxT : φ (e x) ∈ T := by
    refine ⟨?_, Set.mem_iInter.2 fun l ↦ hG l⟩
    rw [Set.mem_preimage, φ.symm_apply_apply]
    refine ⟨e.map_source hxi, ?_⟩
    rw [Set.mem_preimage, e.left_inv hxi]
    exact ⟨x.2, Set.mem_iInter.2 hxN⟩
  refine ⟨e.source ∩ e ⁻¹' (φ ⁻¹' T), e.isOpen_inter_preimage (hT.preimage φ.continuous),
    ⟨hxi, hxT⟩, H,
    AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn_fin hT hHd _ hxT, ?_⟩
  intro y hy
  have hy' : e.symm (φ.symm (φ (e y))) = y := by
    rw [φ.symm_apply_apply, e.left_inv hy.1.1]
  change g y = g' (e.symm (φ.symm (φ (e y))))
  rw [hy']
  have h : g' y = g y := dite_eq_left y.2
  exact h.symm

/-- Over an affine open `W` of the base of a finite morphism, every section over `p⁻¹ W`
evaluates, at each complex point, to a root of one monic polynomial whose coefficients are
evaluations of sections over `W` at the image point. -/
private theorem exists_monic_evaluate_root_of_finite {X Y : Over CSpec} (p : X ⟶ Y)
    [IsFinite p.left] {W : Y.left.Opens} (hW : IsAffineOpen W) (s : Γ(X.left, p.left ⁻¹ᵁ W)) :
    ∃ (d : ℕ) (b : Fin d → Γ(Y.left, W)), ∀ z : ComplexPoint X,
      z ∈ Point.overOpen (p.left ⁻¹ᵁ W) →
        Point.evaluate (p.left ⁻¹ᵁ W) s z ^ d + ∑ l : Fin d,
          Point.evaluate W (b l) (Point.map p z) * Point.evaluate (p.left ⁻¹ᵁ W) s z ^ (l : ℕ) =
            0 := by
  obtain ⟨P, hPm, hP⟩ := IsIntegralHom.isIntegral_app p.left W hW s
  refine ⟨P.natDegree, fun l ↦ P.coeff l, fun z hz ↦ ?_⟩
  let ψ := (Point.evaluationHom (p.left ⁻¹ᵁ W) ⟨z, hz⟩).hom
  have hψ : ∀ t, ψ t = Point.evaluate (p.left ⁻¹ᵁ W) t z := fun t ↦
    Point.evaluationHom_apply _ ⟨z, hz⟩ t
  have hb : ∀ l : ℕ, (ψ.comp (p.left.app W).hom) (P.coeff l) =
      Point.evaluate W (P.coeff l) (Point.map p z) := fun l ↦
    (hψ ((p.left.app W).hom (P.coeff l))).trans (Point.evaluate_map p W (P.coeff l) z).symm
  have h0 := congrArg ψ hP
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
    hPm.coeff_natDegree, map_one, one_mul, Finset.sum_range] at h0
  simp only [hb, hψ] at h0
  exact (add_comm _ _).trans h0

/-- Along a finite morphism, the evaluations of sections over the preimage of an affine open
of the base, composed with a continuous lift of a holomorphic map from a complex manifold, are
holomorphic. -/
private theorem isHolFun_evaluate_preimage_of_finite {X Y : Over CSpec}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (p : X ⟶ Y) [IsFinite p.left]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace V Z] [IsManifold 𝓘(ℂ, V) ω Z]
    [T2Space Z] [SecondCountableTopology Z]
    (f : Z → ComplexPoint X) (hf : Continuous f)
    (hpf : an_IsHom (an_manifoldSpace V Z) (f4_analytification Y) (Point.map p ∘ f))
    {W : Y.left.Opens} (hW : IsAffineOpen W) (s : Γ(X.left, p.left ⁻¹ᵁ W)) :
    (an_manifoldSpace V Z).IsHolFun
      (fun x : f ⁻¹' Point.overOpen (p.left ⁻¹ᵁ W) ↦ Point.evaluate (p.left ⁻¹ᵁ W) s (f x)) := by
  obtain ⟨d, b, hb⟩ := exists_monic_evaluate_root_of_finite p hW s
  refine manifold_isHolFun_of_monic_root (W := f ⁻¹' Point.overOpen (p.left ⁻¹ᵁ W))
    ((Point.isOpen_overOpen _).preimage hf)
    (fun l x ↦ Point.evaluate W (b l) (Point.map p (f x))) (fun l ↦ ?_) _ ?_
    fun x ↦ hb (f x) x.2
  · have h := hpf.2 _ (Point.isOpen_overOpen W) _ (f4_isHolFun_evaluate Y W (b l))
    exact anrem_isHolFun_restrict (U := (Point.map p ∘ f) ⁻¹' Point.overOpen W)
      (V := f ⁻¹' Point.overOpen (p.left ⁻¹ᵁ W)) _
      (fun x hx ↦ (Point.mem_overOpen_map_iff p (f x) W).2 hx) h
  · exact (anb_isHolFun_continuous _ (f4_isHolFun_evaluate X _ s)).comp
      ((hf.comp continuous_subtype_val).subtype_mk fun x ↦ x.2)

/-- Along a finite morphism, the evaluations of all regular functions, composed with a
continuous lift of a holomorphic map from a complex manifold, are holomorphic: locally they are
quotients of evaluations of sections over preimages of affine opens. -/
private theorem isHolFun_evaluate_of_finite {X Y : Over CSpec}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (p : X ⟶ Y) [IsFinite p.left]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace V Z] [IsManifold 𝓘(ℂ, V) ω Z]
    [T2Space Z] [SecondCountableTopology Z]
    (f : Z → ComplexPoint X) (hf : Continuous f)
    (hpf : an_IsHom (an_manifoldSpace V Z) (f4_analytification Y) (Point.map p ∘ f))
    {U : X.left.Opens} (s : Γ(X.left, U)) :
    (an_manifoldSpace V Z).IsHolFun (fun x : f ⁻¹' Point.overOpen U ↦ Point.evaluate U s (f x)) := by
  apply SingularCycles.holFun_of_local
  intro x
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (Point.map p (f x)).underlying) (by trivial)
  have hW' : IsAffineOpen (p.left ⁻¹ᵁ W) := hW.preimage p.left
  have hxW' : (f x).underlying ∈ p.left ⁻¹ᵁ W := (Point.mem_overOpen_map_iff p (f x) W).1 hxW
  obtain ⟨t, hle, hxt⟩ := hW'.exists_basicOpen_le (V := U ⊓ p.left ⁻¹ᵁ W)
    ⟨(f x).underlying, Opens.mem_inf.2 ⟨x.2, hxW'⟩⟩ hxW'
  have hleU : X.left.basicOpen t ≤ U := hle.trans inf_le_left
  let s' : Γ(X.left, X.left.basicOpen t) := X.left.presheaf.map (homOfLE hleU).op s
  obtain ⟨m, b, hb⟩ := Point.exists_evaluate_basicOpen_eq_div (X := X) hW' t s'
  let N : Set Z := f ⁻¹' Point.overOpen (X.left.basicOpen t)
  have hNsub : N ⊆ f ⁻¹' Point.overOpen (p.left ⁻¹ᵁ W) := fun _ hy ↦ X.left.basicOpen_le t hy
  refine ⟨N, fun _ hy ↦ hleU hy, (Point.isOpen_overOpen _).preimage hf, hxt, ?_⟩
  have hB := anrem_isHolFun_restrict _ hNsub
    (isHolFun_evaluate_preimage_of_finite p f hf hpf hW b)
  have hT := anrem_isHolFun_restrict _ hNsub
    (isHolFun_evaluate_preimage_of_finite p f hf hpf hW t)
  have hn (y : N) : Point.evaluate (p.left ⁻¹ᵁ W) t (f y) ^ m ≠ 0 :=
    pow_ne_zero _ ((Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero t (f y) (hNsub y.2)).mp y.2)
  have hpow := ((an_manifoldSpace V Z).atlas.holSubring N).pow_mem hT m
  have hinv := SingularCycles.holFun_inv _ _ hpow hn
  have hdiv := anrem_isHolFun_mul _ hB hinv
  convert hdiv using 2 with y
  rw [Point.evaluate_res hleU s (f y) y.2]
  exact (hb (f y) y.2).trans (div_eq_mul_inv _ _)

/-- Proofs for L3.2b: a continuous lift, along a finite morphism, of a holomorphic map from a
complex manifold is holomorphic. Source: Grauert–Remmert, *Coherent Analytic Sheaves* (1984), §2.3
(finite maps; citation not checked against the text); SGA 1 (1971), Exposé XII, §1.1 (citation not
checked against the text). -/
theorem isHom_lift_of_finite_aux {X Y : Over CSpec}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (p : X ⟶ Y) [IsFinite p.left]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace V Z] [IsManifold 𝓘(ℂ, V) ω Z]
    [T2Space Z] [SecondCountableTopology Z]
    (f : Z → ComplexPoint X) (hf : Continuous f)
    (hpf : an_IsHom (an_manifoldSpace V Z) (f4_analytification Y) (Point.map p ∘ f)) :
    an_IsHom (an_manifoldSpace V Z) (f4_analytification X) f := by
  rw [an_isHom_iff_chart]
  refine ⟨hf, fun k ↦ ?_⟩
  have hcoords : ∀ j : Fin k.val.n, (an_manifoldSpace V Z).IsHolFun
      (fun x : f ⁻¹' k.val.dom ↦ Point.evaluate k.val.U.val (k.val.coord j) (f x)) :=
    fun j ↦ isHolFun_evaluate_of_finite p f hf hpf (k.val.coord j)
  intro i x hx
  let C := (an_manifoldSpace V Z).atlas.chart i
  choose W hW hxW G hG heq using fun j ↦ hcoords j ⟨x, hx.1⟩ i hx.2
  obtain ⟨Q, hQ, htrace⟩ := anb_exists_open_trace C (isOpen_iInter_of_finite hW)
  let H : (Fin C.n → ℂ) → (Fin k.val.n → ℂ) := fun y j ↦ G j y
  have hH : AnalyticAt ℂ H (C.toFun x) := analyticAt_pi_iff.2 hG
  refine ⟨Q ∩ {y | AnalyticAt ℂ H y}, hQ.inter (isOpen_analyticAt ℂ H),
    ⟨(htrace x hx.2).2 (Set.mem_iInter.2 hxW), hH⟩, H, fun _ hy ↦ hy.2, ?_⟩
  intro y hy hyQ
  funext j
  exact heq j ⟨y, hy.1⟩ ⟨Set.mem_iInter.1 ((htrace y hy.2).1 hyQ.1) j, hy.2⟩

/-- Proofs for L3.3'(i): the classifying map of `D` into the chosen ordinary model is
holomorphic.
Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 148–150, and proof of Theorem `thm:transfer`, TeX 369
(checked against source). -/
theorem chosenModel_paperClassifyingMap_isHom_aux {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n)
    [LocallyOfFiniteType (Over.mk (g34ChosenOrdinaryModel n hn).πM).hom]
    [QuasiCompact (Over.mk (g34ChosenOrdinaryModel n hn).πM).hom]
    [IsSeparated (Over.mk (g34ChosenOrdinaryModel n hn).πM).hom] :
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B)
      (f4_analytification (Over.mk (g34ChosenOrdinaryModel n hn).πM))
      (G34PDBridge.paperClassifyingMap (g34ChosenOrdinaryModel n hn).pt D.obj D.thetaType) := by
  obtain ⟨hc, hcoords⟩ := G34Q0HoloSteps.chosenModel_paperClassifyingMap_affineEvaluations hn D
    (exists_cTrimClassifyingChart hn D (cTrimNativeWitness_nonempty hn D))
  exact G34PaperModuliA2W.isHom_of_affineEvaluations _ _ _ hc hcoords

/-- Proofs for L3.3'(ii): holomorphy of the classifying map of `D` transfers between two
fine ordinary models.
Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 148–150 (checked against source); FLT port at
6e837e75, `PolarisedAbelianScheme.Satisfying.IsFineModuli` (uniqueness of the fine moduli). -/
theorem paperClassifyingMap_isHom_transfer_aux {n : ℕ} (M M' : OrdinaryModel n)
    (D : MarkedFibres n)
    [LocallyOfFiniteType (Over.mk M.πM).hom] [QuasiCompact (Over.mk M.πM).hom]
    [IsSeparated (Over.mk M.πM).hom]
    [LocallyOfFiniteType (Over.mk M'.πM).hom] [QuasiCompact (Over.mk M'.πM).hom]
    [IsSeparated (Over.mk M'.πM).hom]
    (h : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk M.πM))
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType)) :
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk M'.πM))
      (G34PDBridge.paperClassifyingMap M'.pt D.obj D.thetaType) := by
  obtain ⟨f, hf⟩ :=
    G34Q0HoloSteps.exists_pointMap_paperClassifyingMap_eq M.fine M'.fine D.obj D.thetaType
  rw [hf]
  exact anrem_isHom_comp _ _ _ h (f4_map_isHom f)

end HodgeLean.Foundations.Program.G34Native.G34Q0CoverageInputSteps
