module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
public import HodgeLean.Foundations.Program.SchoenCycleS3LinearPoints
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitPullback
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarAutomorphismSteps
import HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
import HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps

import all HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorusDefs

/-! # HMWC continuity supplier proofs -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.SupplierProofs

open G34PaperHmwc G34PaperModuliA2W G34HModForgetFrameCarrier BoundaryPeriodTorus
open AlgebraicGeometry.ComplexProjectiveSpace

local notation "B" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

local notation "ProjC[" d "]" =>
  Proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)

section CoverMultiplication

open SatisfyingUniversalFamily
open CategoryTheory.CartesianMonoidalCategory

private def pushOverPoint {S S' : Scheme.{0}} {A : Over S} {A' : Over S'}
    (g : S ⟶ S') (f : A.left ⟶ A'.left) (hf : A.hom ≫ g = f ≫ A'.hom)
    {T : Over S} (p : T ⟶ A) : Over.mk (T.hom ≫ g) ⟶ A' :=
  Over.homMk (p.left ≫ f) (by
    change (p.left ≫ f) ≫ A'.hom = T.hom ≫ g
    rw [Category.assoc, ← hf, Over.w_assoc])

private theorem pushOverPoint_mul {S S' : Scheme.{0}} {A : Over S} {A' : Over S'}
    [MonObj A] [MonObj A'] (g : S ⟶ S') (f : A.left ⟶ A'.left)
    (hf : A.hom ≫ g = f ≫ A'.hom)
    (hmul : μ[A].left ≫ f =
      pullback.map A.hom A.hom A'.hom A'.hom f f g hf hf ≫ μ[A'].left)
    {T : Over S} (x y : T ⟶ A) :
    pushOverPoint g f hf (x * y) = pushOverPoint g f hf x * pushOverPoint g f hf y := by
  apply Over.OverMorphism.ext
  simp only [Hom.mul_def]
  change ((lift x y).left ≫ μ[A].left) ≫ f =
    (lift (pushOverPoint g f hf x) (pushOverPoint g f hf y)).left ≫ μ[A'].left
  have hpair : (lift x y).left ≫ pullback.map A.hom A.hom A'.hom A'.hom f f g hf hf =
      (lift (pushOverPoint g f hf x) (pushOverPoint g f hf y)).left := by
    apply pullback.hom_ext
    · simp only [Over.lift_left, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · simp only [Over.lift_left, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      rfl
  rw [Category.assoc, hmul, ← Category.assoc, hpair]

private theorem overPointMul_left_congr {S T : Scheme.{0}} {A : Over S} [MonObj A]
    {t t' : T ⟶ S} (ht : t = t') {x y : Over.mk t ⟶ A} {x' y' : Over.mk t' ⟶ A}
    (hx : x.left = x'.left) (hy : y.left = y'.left) : (x * y).left = (x' * y').left := by
  subst t'
  rw [Over.OverMorphism.ext hx, Over.OverMorphism.ext hy]

private theorem testIso_inv_map_mul {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    (X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ)
    (x y : SchemeHomOver (𝟙 CSpec) X.val.f) :
    let e := M.testIso hn ℂ (𝟙 CSpec) X
    let p (z : SchemeHomOver (𝟙 CSpec) X.val.f) :=
      Point.map e.inv (Over.homMk z.1 z.2 : ComplexPoint (Over.mk X.val.f))
    p (X.val.L.mul (𝟙 CSpec) x y) = p x * p y := by
  let q := (M.pt ℂ (𝟙 CSpec) X).1
  let A := M.family hn
  let e := M.testIso hn ℂ (𝟙 CSpec) X
  let p (z : SchemeHomOver (𝟙 CSpec) X.val.f) : ComplexPoint (b1_baseChange A q).total :=
    Point.map e.inv (Over.homMk z.1 z.2)
  change p (X.val.L.mul (𝟙 CSpec) x y) = p x * p y
  let o : CSpec := (default : PrimeSpectrum ℂ)
  obtain ⟨U, hU⟩ := exists_affineOpens_mem (q o)
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_fromSpec q U (by
    rintro _ ⟨z, rfl⟩
    have hz : (show PrimeSpectrum ℂ from z) = o := Subsingleton.elim _ _
    exact hz.symm ▸ hU)
  let σ := Spec.map (CommRingCat.ofHom ψ)
  let hQ := G34HModForgetFrameCarrier.thetaTypeLocally_stable (N := g34N) (n := n) g34Delta
  let hn' : IsUnit ((n : ℕ) : ℂ) := G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn
  have hspec := (M.fine.gluedFamily_fibreIso_spec hn hQ hn' ℂ (𝟙 CSpec) X).1
  have hId : Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = 𝟙 CSpec := by
    simp only [CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨f, hf, hproj⟩ := hspec ℂ (RingHom.id ℂ) U ψ
    (by simpa only [hId, Category.id_comp] using hψ) X.val
    ((PolarisedAbelianScheme.IsPullback.congr_and_id (S' := ℂ)).2 X.val) (𝟙 X.val.A)
    ((SatisfyingUniversalFamily.isLocalPullbackHom_id X.val).congr_base hId.symm)
  let D := affineLocalAbelianData hn hQ hn' M.fine
  let j : CSpec ⟶ (↑U.1 : Scheme.{0}) := σ ≫ U.2.isoSpec.inv
  let i := colimit.ι D.glue.functor U
  let u := (piece M.fine U).val
  let Y : Over (↑U.1 : Scheme.{0}) := Over.mk (u.f ≫ U.2.isoSpec.inv)
  letI : GrpObj Y := transportGrpObj u.L U.2.isoSpec
  let t : Over (↑U.1 : Scheme.{0}) := Over.mk (𝟙 CSpec ≫ j)
  let hbase : t.hom ≫ U.2.isoSpec.hom = 𝟙 CSpec ≫ σ := by
    change ((𝟙 CSpec) ≫ σ ≫ U.2.isoSpec.inv) ≫ U.2.isoSpec.hom = (𝟙 CSpec) ≫ σ
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨hsq, hmul, _, _⟩ := hf
  let ypt (z : SchemeHomOver (𝟙 CSpec) X.val.f) : SchemeHomOver (t.hom ≫ U.2.isoSpec.hom) u.f :=
    ⟨z.1 ≫ f, by rw [Category.assoc, hsq.w, ← Category.assoc, z.2, hbase]⟩
  let loc (z : SchemeHomOver (𝟙 CSpec) X.val.f) : t ⟶ Y :=
    (transportHomEquiv U.2.isoSpec t).symm (ypt z)
  have hloc : loc (X.val.L.mul (𝟙 CSpec) x y) = loc x * loc y := by
    apply (transportHomEquiv U.2.isoSpec t).injective
    rw [transportHomEquiv_mul]
    simp only [loc, Equiv.apply_symm_apply]
    apply Subtype.ext
    change (X.val.L.mul (𝟙 CSpec) x y).1 ≫ f = (u.L.mul _ _ _).1
    exact (hmul (𝟙 CSpec) x y).trans (mul_val_congr u.L hbase.symm _ _ _ _ rfl rfl)
  have hi : Y.hom ≫ U.1.ι = i ≫ A.total.hom :=
    (D.glue.isPullback_natTrans_ι_toBase U).w
  have hmul_i : μ[Y].left ≫ i =
      pullback.map Y.hom Y.hom A.total.hom A.total.hom i i U.1.ι hi hi ≫
        μ[A.total].left := D.exists_grpObj.choose_spec.2 U
  let P := pullback.fst A.total.hom q
  have hp (z : SchemeHomOver (𝟙 CSpec) X.val.f) :
      (p z).left ≫ P = (pushOverPoint (A := Y) (A' := A.total) U.1.ι i hi (loc z)).left := by
    simp only [Category.id_comp] at hproj
    have hproj' : e.inv.left ≫ P = f ≫ i := hproj
    change (z.1 ≫ e.inv.left) ≫ P = (z.1 ≫ f) ≫ i
    exact (Category.assoc z.1 e.inv.left P).trans
      ((congrArg (z.1 ≫ ·) hproj').trans (Category.assoc z.1 f i).symm)
  have hbaseChange : (b1_baseChange A q).total.hom ≫ q = P ≫ A.total.hom :=
    pullback.condition.symm
  have hpmul :=
    pushOverPoint_mul q P hbaseChange (b1_baseChange_mul_fst A q) (p x) (p y)
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (p (X.val.L.mul (𝟙 CSpec) x y)).left ≫ P = (p x * p y).left ≫ P
    rw [hp]
    have hloc' := congrArg (fun z ↦ (pushOverPoint (A := Y) (A' := A.total) U.1.ι i hi z).left) hloc
    refine hloc'.trans ?_
    rw [pushOverPoint_mul (A := Y) (A' := A.total) U.1.ι i hi hmul_i]
    have hι : U.2.isoSpec.inv ≫ U.1.ι = U.2.fromSpec := U.2.isoSpec_inv_ι
    have hj : j ≫ U.1.ι = q :=
      (Category.assoc σ U.2.isoSpec.inv U.1.ι).trans ((congrArg (σ ≫ ·) hι).trans hψ.symm)
    have hT : t.hom ≫ U.1.ι = (𝟙 CSpec) ≫ q :=
      (Category.assoc (𝟙 CSpec) j U.1.ι).trans (congrArg ((𝟙 CSpec) ≫ ·) hj)
    exact (overPointMul_left_congr hT (hp x).symm (hp y).symm).trans
      (congrArg (fun z ↦ z.left) hpmul).symm
  · exact (Over.w (p (X.val.L.mul (𝟙 CSpec) x y))).trans (Over.w (p x * p y)).symm

/-- The ordinary test comparison carries the group product on the presenting complex
points to the product in the glued fibre.
Source: G34 v1.5, §2.1 `subsec:moduli` (checked against source), and
`IsFineModuli.gluedFamily_fibreIso_spec`. -/
theorem ordinaryTestIso_inv_map_mul {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    (X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ) :
    letI := X.val.L.grpObjOverMk
    ∀ x y : ComplexPoint (Over.mk X.val.f),
      Point.map (M.testIso hn ℂ (𝟙 CSpec) X).inv (x * y) =
        Point.map (M.testIso hn ℂ (𝟙 CSpec) X).inv x *
          Point.map (M.testIso hn ℂ (𝟙 CSpec) X).inv y := by
  let _ := X.val.L.grpObjOverMk
  intro x y
  have h := testIso_inv_map_mul hn M X (overHomToSchemeHomOver x) (overHomToSchemeHomOver y)
  rw [← X.val.L.overHomToSchemeHomOver_mul] at h
  exact h

#print axioms ordinaryTestIso_inv_map_mul

private theorem precomposeFibreComparison_isMonHom {M M' : Over CSpec}
    (A : RelativeAbelianScheme M.left) (c : M' ⟶ M)
    (q : ComplexPoint M) (q' : ComplexPoint M') (h : q = q' ≫ c) :
    IsMonHom (pullbackClassifyingFibreIso c A q q' h (Iso.refl _)).hom := by
  subst q
  let e := (b1_complexFiber_baseChangeIso A c q').symm
  have he : IsMonHom e.hom := by
    obtain ⟨d, hd, hd_fst⟩ := b1_baseChange_comp_iso A c.left q'.left
    have hde : d.hom = e.hom := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · refine hd_fst.trans ?_
        exact (pullbackLeftPullbackSndIso_hom_fst A.total.hom c.left q'.left).symm
      · exact (Over.w d.hom).trans (Over.w e.hom).symm
    exact hde ▸ hd
  change IsMonHom (e.hom ≫ 𝟙 _ ≫ 𝟙 _)
  simpa only [Category.comp_id] using he

private theorem comparison_cancel_carrier {M M' X Y : Over CSpec}
    (A : RelativeAbelianScheme M.left) (c : M' ⟶ M)
    (q : ComplexPoint M) (q' : ComplexPoint M') (h : q = q' ≫ c)
    (e : (b1_complexFiber A q).total ≅ X) (k : X ≅ Y) :
    (pullbackClassifyingFibreIso c A q q' h (e ≪≫ k) ≪≫ k.symm).hom =
      (pullbackClassifyingFibreIso c A q q' h (Iso.refl _)).hom ≫ e.hom := by
  change (_ ≫ _ ≫ e.hom ≫ k.hom) ≫ k.inv = (_ ≫ _ ≫ 𝟙 _) ≫ e.hom
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]

private theorem map_testIso_mul {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    (X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ)
    (x y : ComplexPoint (b1_baseChange (M.family hn) (M.pt ℂ (𝟙 CSpec) X).1).total) :
    let e := M.testIso hn ℂ (𝟙 CSpec) X
    let p (z : ComplexPoint (b1_baseChange (M.family hn) (M.pt ℂ (𝟙 CSpec) X).1).total) :
        SchemeHomOver (𝟙 CSpec) X.val.f := ⟨(z ≫ e.hom).left, (z ≫ e.hom).w⟩
    p (x * y) = X.val.L.mul (𝟙 CSpec) (p x) (p y) := by
  let A := b1_baseChange (M.family hn) (M.pt ℂ (𝟙 CSpec) X).1
  let e : A.total ≅ Over.mk X.val.f := M.testIso hn ℂ (𝟙 CSpec) X
  let points := overHomEquivSchemeHomOver (Over.mk (𝟙 CSpec)) X.val.f
  let v (z : ComplexPoint A.total) := points (z ≫ e.hom)
  let p (z : SchemeHomOver (𝟙 CSpec) X.val.f) : ComplexPoint A.total :=
    points.symm z ≫ e.inv
  have hv (z : ComplexPoint A.total) : p (v z) = z := by
    simp only [p, v, Equiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hp (a b : SchemeHomOver (𝟙 CSpec) X.val.f) (hab : p a = p b) : a = b := by
    exact points.symm.injective ((cancel_mono e.inv).mp hab)
  change v (x * y) = X.val.L.mul (𝟙 CSpec) (v x) (v y)
  apply hp
  rw [hv]
  have hmul : p (X.val.L.mul (𝟙 CSpec) (v x) (v y)) = p (v x) * p (v y) :=
    testIso_inv_map_mul hn M X (v x) (v y)
  rw [hmul, hv, hv]

theorem coverToFramed_map_mul_aux {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) (m : B)
    (x y : ComplexPoint (b1_complexFiber C.family (C.lift m)).total) :
    let toPt (z : ComplexPoint (b1_complexFiber C.family (C.lift m)).total) :
        SchemeHomOver (𝟙 CSpec) (C.obj m).f :=
      ⟨(Point.map (C.toFramed m).hom z).left, (Point.map (C.toFramed m).hom z).w⟩
    toPt (x * y) = (C.obj m).L.mul (𝟙 CSpec) (toPt x) (toPt y) := by
  let hθ (m' : B) :=
    thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
      (C.obj m') (C.thetaType m')
  let X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ :=
    ⟨(C.obj m).toPolarisedAbelianScheme, hθ m⟩
  let q : ComplexPoint (Over.mk C.M.πM) :=
    Over.homMk (C.M.pt ℂ (𝟙 CSpec) X).1 (C.M.pt ℂ (𝟙 CSpec) X).2
  have hq : q = C.lift m ≫ C.κ := Over.OverMorphism.ext
    (C.forget ℂ (𝟙 CSpec) (C.obj m) (hθ m) (C.lift m).left (C.classifies m)).symm
  let A := b1_baseChange (C.M.family hn) (C.M.pt ℂ (𝟙 CSpec) X).1
  let A' := b1_complexFiber C.family (C.lift m)
  let e : A.total ≅ Over.mk (C.obj m).f := C.M.testIso hn ℂ (𝟙 CSpec) X
  let f : A'.total ⟶ A.total :=
    (pullbackClassifyingFibreIso (M := Over.mk C.M.πM) C.κ
      (C.M.family hn) q (C.lift m) hq (Iso.refl A.total)).hom
  have hmap : (C.toFramed m).hom = f ≫ e.hom :=
    comparison_cancel_carrier (M := Over.mk C.M.πM) (M' := C.base)
      (X := Over.mk (C.obj m).f) (C.M.family hn) C.κ q (C.lift m) hq e (C.objIso m)
  letI : IsMonHom f :=
    precomposeFibreComparison_isMonHom (M := Over.mk C.M.πM) (C.M.family hn) C.κ q (C.lift m) hq
  have hmul : (x * y) ≫ f = x ≫ f * y ≫ f := MonObj.mul_comp x y f
  let v (z : ComplexPoint A.total) : SchemeHomOver (𝟙 CSpec) (C.obj m).f :=
    ⟨(z ≫ e.hom).left, (z ≫ e.hom).w⟩
  let toPt (z : ComplexPoint A'.total) : SchemeHomOver (𝟙 CSpec) (C.obj m).f :=
    ⟨(z ≫ (C.toFramed m).hom).left, (z ≫ (C.toFramed m).hom).w⟩
  have hp (z : ComplexPoint A'.total) : toPt z = v (z ≫ f) :=
    Subtype.ext ((congrArg (fun g ↦ (z ≫ g).left) hmap).trans
      (congrArg Over.Hom.left (Category.assoc z f e.hom).symm))
  change toPt (x * y) = (C.obj m).L.mul (𝟙 CSpec) (toPt x) (toPt y)
  simp only [hp, hmul]
  exact map_testIso_mul hn C.M X (x ≫ f) (y ≫ f)

end CoverMultiplication

private theorem modelThetaCover_eq_exponential
    (F : Submodule ℂ (TensorProduct ℤ ℂ Λ)) (W : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (R : b2_IsRiemannForm Λ F Q) (v : b5_V Λ F) :
    letI := b5_groupObj Λ F W Q R
    letI : IsIntegral (b5_model Λ F W Q).left := b5_integral Λ F W Q R
    letI := b5_smooth Λ F W Q R
    letI := b5_projective Λ F W Q R
    b5_thetaCover Λ F W Q R v =
      (complexExponential (b5_model Λ F W Q) (dim (b5_model Λ F W Q).left)
        (b5_periodDerivative Λ F W Q R v)).toMul := by
  letI := b5_groupObj Λ F W Q R
  letI : IsIntegral (b5_model Λ F W Q).left := b5_integral Λ F W Q R
  letI := b5_smooth Λ F W Q R
  letI := b5_projective Λ F W Q R
  letI := b2_latticeMap_discrete F W
  letI : IsCommMonObj (b5_model Λ F W Q) := b5_commutative Λ F W Q R
  have hCover := b56_cover_of _ _ (b5_theta_descent Λ F W Q R)
  exact b56_thetaCover_eq_exp (b5_evaluation_irrelevant Λ F W Q R)
    (b5_thetaCover Λ F W Q R) (fun z ↦ rfl)
    (b56_bpf_of (b5_Lcube_basepointFree Λ F W Q R))
    (b5_theta Λ F W Q R) hCover _ (b5_group Λ F W Q R).1
    (b5_group Λ F W Q R).2.1 v

private theorem modelTheta_eq_latticeLoop
    (F : Submodule ℂ (TensorProduct ℤ ℂ Λ)) (W : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (R : b2_IsRiemannForm Λ F Q) (t : ℝ) (l : Λ) :
    let V := b5_model Λ F W Q
    letI := b5_groupObj Λ F W Q R
    letI : IsIntegral V.left := b5_integral Λ F W Q R
    letI : Smooth V.hom := b5_smooth Λ F W Q R
    letI : IsProjective V.hom := b5_projective Λ F W Q R
    b5_thetaEquiv Λ F W Q R (QuotientAddGroup.mk ((t : ℂ) • b2_latticeMap Λ F l)) =
      abelianLatticeLoop V (b5_periodEquiv Λ F W Q R l) (t : UnitAddCircle) := by
  let V := b5_model Λ F W Q
  letI := b5_groupObj Λ F W Q R
  letI : IsIntegral V.left := b5_integral Λ F W Q R
  letI : Smooth V.hom := b5_smooth Λ F W Q R
  letI : IsProjective V.hom := b5_projective Λ F W Q R
  let period := b5_periodEquiv Λ F W Q R l
  change b5_theta Λ F W Q R (QuotientAddGroup.mk ((t : ℂ) • b2_latticeMap Λ F l)) =
    abelianLatticeLoop V period (t : UnitAddCircle)
  rw [b5_theta_descent, map_smul, modelThetaCover_eq_exponential, map_smul]
  have hperiod : b5_periodDerivative Λ F W Q R (b2_coord _ (b2_latticeMap Λ F l)) =
      (period : Fin (dim V.left) → ℂ) := rfl
  rw [hperiod]
  change (complexExponential V (dim V.left) (t • (period : Fin (dim V.left) → ℂ))).toMul = _
  exact congrArg Additive.toMul (complexExponential_smul V (dim V.left) t _)

set_option maxHeartbeats 400000 in
private theorem markedModelTheta_eq_latticeLoop (m : B) (t : ℝ) (l : Λ)
    (P : B → wtr_Variety 4) (hP : P = weil_period_fibre 3 1 (by norm_num)) :
    let thetaFor : b2_fiberTorus latticeSystem filtration m ≃ₜ ComplexPoint (P m).X := by
      rw [hP]
      exact b5_thetaEquiv Λ (filtration m) (weightOne m) (weil_period_E (weil_period_diag 3 1))
        (graphPolarization_riemann m)
    let V := P m
    let marking := weilPeriodIntegralMarking 3 1 (by norm_num) P hP m
    thetaFor (QuotientAddGroup.mk ((filtration m).mkQ
        (graphQuotientLift ((t : ℂ) • graphPeriodShift m l)))) =
      @abelianLatticeLoop V.X V.grp V.integral V.smooth V.projective
        (marking.toFun l) (t : UnitAddCircle) := by
  have hLift : (filtration m).mkQ (graphQuotientLift ((t : ℂ) • graphPeriodShift m l)) =
      (t : ℂ) • b2_latticeMap Λ (filtration m) l := by
    let v : latticeSystem.cFiber m := graphQuotientLift (graphPeriodShift m l)
    exact (congrArg (filtration m).mkQ (map_smul graphQuotientLift (t : ℂ) _)).trans
      ((map_smul (filtration m).mkQ (t : ℂ) v).trans
        (congrArg ((t : ℂ) • ·) (BoundaryPeriodPolarizationProofs.graphPeriodShift_mkQ m l)))
  simp only [hLift]
  cases hP
  exact modelTheta_eq_latticeLoop (filtration m) (weightOne m)
    (weil_period_E (weil_period_diag 3 1)) (graphPolarization_riemann m) t l

set_option maxHeartbeats 400000 in
theorem graphPeriodPoint_eq_abelianLatticeLoop_aux (m : B) (t : ℝ) (l : Λ) :
    let V := boundary_g34_universalFamily.univ m
    let marking := weilPeriodIntegralMarking 3 1 (by norm_num)
      boundary_g34_universalFamily.univ boundary_g34_universalFamily_fibres m
    graphPeriodPoint m t l =
      @abelianLatticeLoop V.X V.grp V.integral V.smooth V.projective
        (marking.toFun l) (t : UnitAddCircle) := by
  exact markedModelTheta_eq_latticeLoop m t l boundary_g34_universalFamily.univ
    boundary_g34_universalFamily_fibres

theorem exists_affineFamily_baseChange_of_surjective_aux
    {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B} (D : AffineFamily C U)
    {S' : CommRingCat.{0}} (φ : D.S ⟶ S') (hφ : Function.Surjective φ.hom)
    (q' : C(U, ComplexPoint (Over.mk (Spec.map φ ≫ D.s))))
    (hq' : ∀ w, (q' w).left ≫ Spec.map φ = (D.q w).left) :
    ∃ (D' : AffineFamily C U) (ψ : D.S ⟶ D'.S) (e : D'.S ≅ S'),
      ψ ≫ e.hom = φ ∧ Function.Surjective ψ.hom ∧
      Spec.map ψ ≫ D.s = D'.s ∧
      Spec.map ψ ≫ D.chart.left = D'.chart.left ∧
      (∀ w, (D'.q w).left ≫ Spec.map ψ = (D.q w).left) ∧
      FramedPolarisedAbelianScheme.IsPullback ψ.hom D.X D'.X := by
  obtain ⟨X', hX'⟩ := FramedPolarisedAbelianScheme.exists_isPullback_type0 φ.hom D.X
  have hData := hX'
  obtain ⟨p, hp, hmul, hlevel, hline, _⟩ := hData
  let i : Spec S' ⟶ Spec D.S := Spec.map φ
  have hi : Spec.map (CommRingCat.ofHom φ.hom) = i :=
    congrArg (fun f : D.S ⟶ S' ↦ Spec.map f) (CommRingCat.ofHom_hom φ)
  have hqLift (w : U) : (q' w).left ≫ Spec.map (CommRingCat.ofHom φ.hom) = (D.q w).left :=
    (congrArg ((q' w).left ≫ ·) hi).trans (hq' w)
  let baseMap : Over.mk (i ≫ D.s) ⟶ Over.mk D.s := Over.homMk i rfl
  let f (w : U) : (C.obj w.val).A ⟶ X'.A :=
    hp.lift (D.fibre w) ((C.obj w.val).f ≫ (q' w).left) (by
      rw [Category.assoc, hqLift w]
      exact (D.fibre_pullback w).w)
  have hf (w : U) : f w ≫ p = D.fibre w := hp.lift_fst _ _ _
  have hf' (w : U) : f w ≫ X'.f = (C.obj w.val).f ≫ (q' w).left := hp.lift_snd _ _ _
  have hfibre (w : U) : IsPullback (f w) (C.obj w.val).f X'.f (q' w).left := by
    apply IsPullback.of_right _ (hf' w) hp
    rw [hf w, hqLift w]
    exact D.fibre_pullback w
  have hq (w : U) : Point.map baseMap (q' w) = D.q w := Over.OverMorphism.ext (hq' w)
  letI : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective φ hφ
  letI : LocallyOfFiniteType D.s := D.finiteType
  let D' : AffineFamily C U :=
    { S := S'
      s := i ≫ D.s
      finiteType := inferInstance
      chart := baseMap ≫ D.chart
      X := X'
      classified := by
        change (i ≫ D.chart.left) ≫ C.thetaInclusion = (C.ptH S' (i ≫ D.s) X').1
        rw [Category.assoc, D.classified]
        exact (C.fine.pt_pullback D.S S' φ.hom D.s (i ≫ D.s) rfl D.X X' hX').symm
      q := q'
      lift_eq := fun w ↦ by rw [Point.map_comp_apply, hq w, D.lift_eq w]
      total := p ≫ D.total
      total_pullback := hp.paste_horiz D.total_pullback
      fibre := f
      fibre_pullback := hfibre
      fibre_mul := by
        intro w T t x y
        apply hp.hom_ext
        · rw [Category.assoc, hf w, hmul]
          refine (D.fibre_mul w t x y).trans ?_
          have ht : t ≫ (D.q w).left =
              (t ≫ (q' w).left) ≫ Spec.map (CommRingCat.ofHom φ.hom) :=
            ((Category.assoc _ _ _).trans (congrArg (t ≫ ·) (hqLift w))).symm
          have hpoint (z : SchemeHomOver t (C.obj w.val).f) :
              z.1 ≫ D.fibre w = (z.1 ≫ f w) ≫ p :=
            ((Category.assoc _ _ _).trans (congrArg (z.1 ≫ ·) (hf w))).symm
          exact SatisfyingUniversalFamily.mul_val_congr D.X.L ht _ _ _ _ (hpoint x) (hpoint y)
        · rw [Category.assoc, hf' w, ← Category.assoc, ((C.obj w.val).L.mul t x y).2]
          exact ((X'.L.mul _ _ _).2).symm
      level := fun w j ↦ by
        apply hp.hom_ext
        · rw [Category.assoc, hf w, Category.assoc, hlevel, ← Category.assoc, hqLift w, D.level]
        · rw [Category.assoc, hf' w, ← Category.assoc, ((C.obj w.val).P j).2,
            Category.id_comp, Category.assoc, (X'.P j).2]
          exact (Category.comp_id ((q' w).left)).symm
      line := fun w ↦ by
        obtain ⟨e⟩ := hline
        obtain ⟨ew⟩ := D.line w
        exact ⟨(Scheme.Modules.pullback (f w)).mapIso e.symm ≪≫
          (Scheme.Modules.pullbackComp (f w) p).app D.X.pol ≪≫
          (Scheme.Modules.pullbackCongr (hf w)).app D.X.pol ≪≫ ew⟩
      comparison := fun w ↦ by rw [← Category.assoc, hf w, D.comparison] }
  exact ⟨D', φ, Iso.refl S', Category.comp_id _, hφ, rfl, rfl, hq', hX'⟩

theorem framedAffine_pushforwardUnit_isIso_aux
    {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B} (D : AffineFamily C U) :
    IsIso (pushforwardUnit D.X.f) := by
  letI : IsProper D.X.f := D.X.bundle.proper
  letI : Smooth D.X.f := D.X.bundle.smooth
  letI : GeometricallyIntegral D.X.f := D.X.bundle.geometricallyIntegral_of_ring
  letI : GeometricallyConnected D.X.f := ⟨fun K _ y W fst snd h ↦ by
    letI : IrreducibleSpace W :=
      GeometricallyIrreducible.geometrically_irreducibleSpace (f := D.X.f) y fst snd h
    infer_instance⟩
  apply module_isIso_of_affine_app
  intro V
  change Function.Bijective (D.X.f.app V.1)
  exact bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
    D.X.f V.1

private theorem pushforwardUnit_app_bijective {Y Z : Scheme} (p : Y ⟶ Z)
    [hp : IsIso (pushforwardUnit p)] (U : Z.Opens) : Function.Bijective (p.app U) := by
  let E := SheafOfModules.evaluation Z.ringCatSheaf (Opposite.op U)
  let e : unit Z ≅ (Scheme.Modules.pushforward p).obj (unit Y) :=
    @asIso Z.Modules _ _ _ (pushforwardUnit p) hp
  exact ConcreteCategory.bijective_of_isIso (E.mapIso e).hom

private theorem openImmersion_appLE_isIso {Y Z : Scheme} (i : Y ⟶ Z) [IsOpenImmersion i]
    (U : Z.Opens) (hU : U ≤ i.opensRange) (V : Y.Opens) (hV : V = i ⁻¹ᵁ U) :
    IsIso (i.appLE U V hV.le) := by
  subst V
  rw [Scheme.Hom.appLE_eq_app]
  exact i.isIso_app U hU

private theorem pullback_open_appTop_bijective {Y Z T : Scheme} (p : Y ⟶ Z)
    [IsIso (pushforwardUnit p)] (i : T ⟶ Z) [IsOpenImmersion i] :
    Function.Bijective (pullback.snd p i).appTop := by
  let U := i.opensRange
  let j := pullback.fst p i
  let q := pullback.snd p i
  have hU : (⊤ : T.Opens) = i ⁻¹ᵁ U := i.preimage_opensRange.symm
  have hj : p ⁻¹ᵁ U = j.opensRange := (Scheme.Hom.opensRange_pullbackFst (f := i) (g := p)).symm
  have hV : (⊤ : (pullback p i).Opens) = j ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    rw [hj, j.preimage_opensRange]
  letI := openImmersion_appLE_isIso i U le_rfl ⊤ hU
  letI := openImmersion_appLE_isIso j (p ⁻¹ᵁ U) hj.le ⊤ hV
  have happ {f g : pullback p i ⟶ Z} (h : f = g) (hf : ⊤ ≤ f ⁻¹ᵁ U)
      (hg : ⊤ ≤ g ⁻¹ᵁ U) : f.appLE U ⊤ hf = g.appLE U ⊤ hg := by
    subst g
    rfl
  have hq : i.appLE U ⊤ hU.le ≫ q.appTop =
      p.app U ≫ j.appLE (p ⁻¹ᵁ U) ⊤ hV.le := by
    change i.appLE U ⊤ hU.le ≫ q.app ⊤ = p.app U ≫ j.appLE (p ⁻¹ᵁ U) ⊤ hV.le
    rw [q.app_eq_appLE, p.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    exact happ (pullback.condition (f := p) (g := i)).symm _ _
  have hb : Function.Bijective (i.appLE U ⊤ hU.le ≫ q.appTop) := by
    rw [hq]
    exact (ConcreteCategory.bijective_of_isIso
      (j.appLE (p ⁻¹ᵁ U) ⊤ hV.le)).comp (pushforwardUnit_app_bijective p U)
  exact (Function.Bijective.of_comp_iff q.appTop (ConcreteCategory.bijective_of_isIso
    (i.appLE U ⊤ hU.le))).mp hb

private theorem line_isInvertible {Y : Scheme} (L : Line Y) :
    Scheme.Modules.IsInvertible L.module := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hx, ⟨e⟩⟩ := L.trivial x
  exact ⟨U, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.module).symm ≪≫ e⟩⟩

private theorem fixedLineAction_hom_eq {Y T : Scheme} (L : Line Y) (neg : Y ⟶ Y)
    (j : T ⟶ Y) (hj : j ≫ neg = j)
    (φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module) :
    (fixedLineAction L neg j hj φ).hom =
      (ModulesPullbackTriv.pc j neg j hj L.module).inv ≫
        (Scheme.Modules.pullback j).map φ.hom := by
  change ((Scheme.Modules.pullbackCongr hj).app L.module).inv ≫
      ((Scheme.Modules.pullbackComp j neg).app L.module).inv ≫
        (Scheme.Modules.pullback j).map φ.hom = _
  simp only [ModulesPullbackTriv.pc, Iso.trans_inv, Category.assoc]

open MonoidalCategory in
private theorem tensorRight_isEquivalence_of_invertible {Y : Scheme} {M : Y.Modules}
    (hM : Scheme.Modules.IsInvertible M) : (tensorRight M).IsEquivalence := by
  obtain ⟨D, _, ⟨e⟩⟩ := hM.exists_tensor_inverse
  let E : Y.Modules ≌ Y.Modules := CategoryTheory.Equivalence.mk (tensorRight M) (tensorRight D)
    ((tensorRightTensor M D).symm ≪≫ (tensoringRight Y.Modules).mapIso e ≪≫
      rightUnitorNatIso Y.Modules).symm
    ((tensorRightTensor D M).symm ≪≫ (tensoringRight Y.Modules).mapIso
      ((β_ D M) ≪≫ e) ≪≫ rightUnitorNatIso Y.Modules)
  exact E.isEquivalence_functor

open MonoidalCategory in
private theorem exists_inversion_with_section_pullback
    {S : Type} [CommRing S] {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of S))
    [IsIso (pushforwardUnit p)] (L : Line Y) (neg : Y ⟶ Y)
    (z : Spec (CommRingCat.of S) ⟶ Y) (hz : z ≫ p = 𝟙 _) (hzneg : z ≫ neg = z)
    (hL : Polarisation.LocIsoOnBase p ((Scheme.Modules.pullback neg).obj L.module) L.module) :
    ∃ φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module,
      (Scheme.Modules.pullback z).map φ.hom =
        (ModulesPullbackTriv.pc z neg z hzneg L.module).hom := by
  let F := Scheme.Modules.pullback z
  let N := (Scheme.Modules.pullback neg).obj L.module
  let c := ModulesPullbackTriv.pc z neg z hzneg L.module
  obtain ⟨D, hD, ⟨ev⟩⟩ := ((line_isInvertible L).pullback z).exists_tensor_inverse
  let Q := (Scheme.Modules.pullback p).obj D
  have hQ : Scheme.Modules.IsInvertible Q := hD.pullback p
  let v : F.obj Q ≅ D :=
    ModulesPullbackTriv.pc z p (𝟙 _) hz D ≪≫ (Scheme.Modules.pullbackId _).app D
  let τ : F.obj L.module ⊗ F.obj Q ≅ unit _ := (Iso.refl _ ⊗ᵢ v) ≪≫ ev
  let δN := Scheme.Modules.pullbackTensorObjIso z N Q
  let δL := Scheme.Modules.pullbackTensorObjIso z L.module Q
  let ρN : F.obj (N ⊗ Q) ≅ unit _ := δN ≪≫ (c ⊗ᵢ Iso.refl _) ≪≫ τ
  let ρL : F.obj (L.module ⊗ Q) ≅ unit _ := δL ≪≫ τ
  have hloc : Polarisation.LocIsoOnBase p (N ⊗ Q) (L.module ⊗ Q) :=
    hL.tensor (fun x ↦ ⟨⊤, Opens.mem_top x, ⟨Iso.refl _⟩⟩)
  obtain ⟨ψ, hψ⟩ :=
    Scheme.Modules.IsInvertible.exists_iso_pullback_mapIso_eq_of_locally_of_rigidified
      p z hz (pushforwardUnit_app_bijective p ⊤).surjective
      (fun r ↦ (pullback_open_appTop_bijective p
        (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))))).surjective)
      (N ⊗ Q) (L.module ⊗ Q) (((line_isInvertible L).pullback neg).tensor hQ)
      ((line_isInvertible L).tensor hQ) ρN ρL hloc
  letI := tensorRight_isEquivalence_of_invertible hQ
  let φ : N ≅ L.module := (tensorRight Q).preimageIso ψ
  have hφ : φ.hom ⊗ₘ 𝟙 Q = ψ.hom := by
    rw [MonoidalCategory.tensorHom_id]
    exact (tensorRight Q).map_preimage ψ.hom
  have hρ : F.map ψ.hom ≫ δL.hom = δN.hom ≫ (c.hom ⊗ₘ 𝟙 (F.obj Q)) := by
    apply (cancel_mono τ.hom).mp
    have h : F.mapIso ψ ≪≫ ρL = ρN := by
      rw [hψ]
      apply Iso.ext
      change (ρN.hom ≫ ρL.inv) ≫ ρL.hom = ρN.hom
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa only [ρL, ρN, Iso.trans_hom, Functor.mapIso_hom, MonoidalCategory.tensorIso_hom,
      Iso.refl_hom, Category.assoc] using congrArg Iso.hom h
  have hn : δN.hom ≫ (F.map φ.hom ⊗ₘ 𝟙 (F.obj Q)) = F.map ψ.hom ≫ δL.hom := by
    have h := Functor.OplaxMonoidal.δ_natural F φ.hom (𝟙 Q)
    rw [F.map_id Q, hφ] at h
    exact h
  have hh := (cancel_epi δN.hom).mp (hn.trans hρ)
  letI := tensorRight_isEquivalence_of_invertible (hQ.pullback z)
  refine ⟨φ, (tensorRight (F.obj Q)).map_injective ?_⟩
  exact (MonoidalCategory.tensorHom_id (F.map φ.hom) (F.obj Q)).symm.trans
    (hh.trans (MonoidalCategory.tensorHom_id c.hom (F.obj Q)))

theorem existsUnique_normalizedInversion_of_locIsoOnBase_aux
    {S : Type} [CommRing S] {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of S))
    [IsIso (pushforwardUnit p)] (L : Line Y) (neg : Y ⟶ Y)
    (hneg : neg ≫ p = p) (z : Spec (CommRingCat.of S) ⟶ Y)
    (hz : z ≫ p = 𝟙 _) (hzneg : z ≫ neg = z)
    (hL : Polarisation.LocIsoOnBase p ((Scheme.Modules.pullback neg).obj L.module)
      L.module) :
    ∃! N : NormalizedInversion L neg z, True := by
  obtain ⟨φ, hφ⟩ := exists_inversion_with_section_pullback p L neg z hz hzneg hL
  let c := ModulesPullbackTriv.pc z neg z hzneg L.module
  refine ⟨⟨φ, hzneg, ?_⟩, trivial, ?_⟩
  · apply Iso.ext
    change (fixedLineAction L neg z hzneg φ).hom = 𝟙 ((Scheme.Modules.pullback z).obj L.module)
    rw [fixedLineAction_hom_eq, hφ, Iso.inv_hom_id]
  · intro N _
    have he : c.inv ≫ (Scheme.Modules.pullback z).map N.iso.hom = 𝟙 _ := by
      have h := congrArg Iso.hom N.normalized
      rw [fixedLineAction_hom_eq] at h
      exact h
    have hN : (Scheme.Modules.pullback z).map N.iso.hom = c.hom := by
      apply (cancel_epi c.inv).mp
      rw [he, Iso.inv_hom_id]
    have hi := Scheme.Modules.IsInvertible.iso_eq_of_pullback_section_map_eq_of_surjective_appTop
      p z hz (pushforwardUnit_app_bijective p ⊤).surjective
      _ _ ((line_isInvertible L).pullback neg) N.iso φ (hN.trans hφ.symm)
    cases N
    cases hi
    rfl

private theorem pullbackComp_identity_hom {Y T : Scheme} (j : T ⟶ Y) (M : Y.Modules) :
    (ModulesPullbackTriv.pc j (𝟙 Y) j (Category.comp_id _) M).hom =
      (Scheme.Modules.pullback j).map ((Scheme.Modules.pullbackId Y).hom.app M) := by
  have h := congr_app (Scheme.Modules.pseudofunctor_left_unitality j) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Category.comp_id, eqToHom_app] at h
  let d := (Scheme.Modules.pullbackComp j (𝟙 Y)).inv.app M
  let a := (Scheme.Modules.pullback j).map ((Scheme.Modules.pullbackId Y).hom.app M)
  have ha : d ≫ a = eqToHom (by simp) :=
    (congrArg (fun k ↦ d ≫ k) (Category.comp_id a).symm).trans h
  apply (cancel_epi d).mp
  simpa only [ModulesPullbackTriv.pc, Iso.trans_hom, Iso.app_hom,
    Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, d, Iso.inv_hom_id_app_assoc]
    using ha.symm

private theorem pullback_inversion_square {Y T : Scheme}
    (L : Line Y) (neg : Y ⟶ Y) (hneg : neg ≫ neg = 𝟙 Y)
    (φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module)
    (j : T ⟶ Y) (hj : j ≫ neg = j) :
    (Scheme.Modules.pullback j).map
        (((Scheme.Modules.pullbackId Y).app L.module).symm ≪≫
          (ModulesPullbackTriv.pc neg neg (𝟙 Y) hneg L.module).symm ≪≫
          (Scheme.Modules.pullback neg).mapIso φ ≪≫ φ).hom =
      (fixedLineAction L neg j hj φ ≪≫ fixedLineAction L neg j hj φ).hom := by
  let F := Scheme.Modules.pullback j
  let G := Scheme.Modules.pullback neg
  let c := ModulesPullbackTriv.pc j neg j hj L.module
  let c' := ModulesPullbackTriv.pc j neg j hj (G.obj L.module)
  let d := ModulesPullbackTriv.pc neg neg (𝟙 Y) hneg L.module
  let u := (Scheme.Modules.pullbackId Y).app L.module
  have hc : F.map d.hom ≫ F.map u.hom = c'.hom ≫ c.hom := by
    have h := ModulesPullbackTriv.pc_assoc j neg neg j (𝟙 Y) j hj hneg
      (Category.comp_id _) hj L.module
    rw [pullbackComp_identity_hom] at h
    exact h
  have hc' : F.map u.inv ≫ F.map d.inv = c.inv ≫ c'.inv := by
    have hi : F.mapIso d ≪≫ F.mapIso u = c' ≪≫ c := Iso.ext hc
    simpa only [Iso.trans_inv, Functor.mapIso_inv] using congrArg Iso.inv hi
  have hn : c'.inv ≫ F.map (G.map φ.hom) = F.map φ.hom ≫ c.inv :=
    ModulesPullbackTriv.pc_inv_naturality j neg j hj φ.hom
  simp only [Iso.trans_hom, fixedLineAction_hom_eq]
  change F.map (u.inv ≫ d.inv ≫ G.map φ.hom ≫ φ.hom) =
    (c.inv ≫ F.map φ.hom) ≫ c.inv ≫ F.map φ.hom
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hc', reassoc_of% hn]

private theorem section_detects_unit_maps {Y Z : Scheme} (p : Y ⟶ Z)
    [IsIso (pushforwardUnit p)] (z : Z ⟶ Y) (hz : z ≫ p = 𝟙 Z) (a b : unit Y ⟶ unit Y)
    (h : (Scheme.Modules.pullback z).map a = (Scheme.Modules.pullback z).map b) : a = b := by
  have hp := (pushforwardUnit_app_bijective p ⊤).surjective
  have hzapp : p.appTop ≫ z.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hz, Scheme.Hom.id_appTop]
  have hcomp (r : Γ(Z, ⊤)) : z.appTop (p.appTop r) = r := by
    change (p.appTop ≫ z.appTop) r = r
    rw [hzapp, CommRingCat.id_apply]
  have hinj : Function.Injective z.appTop := by
    intro r s hrs
    obtain ⟨r', rfl⟩ := hp r
    obtain ⟨s', rfl⟩ := hp s
    exact congrArg p.appTop ((hcomp r').symm.trans (hrs.trans (hcomp s')))
  let A := Scheme.Modules.pullbackPushforwardAdjunction z
  have hadj (k : unit Y ⟶ unit Y) :
      A.homEquiv _ _ ((Scheme.Modules.pullback z).map k ≫ (pullbackUnit z).hom) =
        k ≫ pushforwardUnit z := by
    rw [Adjunction.homEquiv_naturality_left, pullbackUnit_adjunct]
  have he : a ≫ pushforwardUnit z = b ≫ pushforwardUnit z := by
    rw [← hadj a, ← hadj b, h]
  have htop : a.app ⊤ (1 : Γ(Y, ⊤)) = b.app ⊤ (1 : Γ(Y, ⊤)) :=
    hinj (congrArg (fun k ↦ k.app ⊤ (1 : Γ(Y, ⊤))) he)
  apply (SheafOfModules.unitHomEquiv (unit Y)).injective
  ext V
  let i : Opposite.op (⊤ : Y.Opens) ⟶ V :=
    (homOfLE (show V.unop ≤ (⊤ : Y.Opens) from le_top)).op
  have ha := PresheafOfModules.naturality_apply a.val i (1 : Γ(Y, ⊤))
  have hb := PresheafOfModules.naturality_apply b.val i (1 : Γ(Y, ⊤))
  change a.val.app V ((Y.ringCatSheaf.obj.map i) 1) =
    (unit Y).val.map i (a.app ⊤ (1 : Γ(Y, ⊤))) at ha
  change b.val.app V ((Y.ringCatSheaf.obj.map i) 1) =
    (unit Y).val.map i (b.app ⊤ (1 : Γ(Y, ⊤))) at hb
  rw [htop] at ha
  change a.val.app V (1 : Γ(Y, V.unop)) = b.val.app V (1 : Γ(Y, V.unop))
  simpa only [map_one] using ha.trans hb.symm

open MonoidalCategory in
private theorem section_detects_line_maps {Y Z : Scheme} (p : Y ⟶ Z)
    [IsIso (pushforwardUnit p)] (z : Z ⟶ Y) (hz : z ≫ p = 𝟙 Z) (L : Line Y)
    (a b : L.module ⟶ L.module)
    (h : (Scheme.Modules.pullback z).map a = (Scheme.Modules.pullback z).map b) : a = b := by
  obtain ⟨D, hD, ⟨u⟩⟩ := (line_isInvertible L).exists_tensor_inverse
  let F := Scheme.Modules.pullback z
  let δ := Scheme.Modules.pullbackTensorObjIso z L.module D
  have ht : F.map (a ⊗ₘ 𝟙 D) = F.map (b ⊗ₘ 𝟙 D) := by
    apply (cancel_mono δ.hom).mp
    calc
      _ = δ.hom ≫ (F.map a ⊗ₘ F.map (𝟙 D)) :=
        (Functor.OplaxMonoidal.δ_natural F a (𝟙 D)).symm
      _ = δ.hom ≫ (F.map b ⊗ₘ F.map (𝟙 D)) := by
        exact congrArg (fun k ↦ δ.hom ≫ (k ⊗ₘ F.map (𝟙 D))) h
      _ = _ := Functor.OplaxMonoidal.δ_natural F b (𝟙 D)
  have he := section_detects_unit_maps p z hz
    (u.inv ≫ (a ⊗ₘ 𝟙 D) ≫ u.hom) (u.inv ≫ (b ⊗ₘ 𝟙 D) ≫ u.hom)
    (by
      simp only [Functor.map_comp]
      exact congrArg (fun k ↦ F.map u.inv ≫ k ≫ F.map u.hom) ht)
  have htensor := (cancel_mono u.hom).mp ((cancel_epi u.inv).mp he)
  letI := tensorRight_isEquivalence_of_invertible hD
  apply (tensorRight D).map_injective
  exact (MonoidalCategory.tensorHom_id a D).symm.trans
    (htensor.trans (MonoidalCategory.tensorHom_id b D))

theorem fixedLineAction_trans_self_of_normalizedInversion_aux
    {Y Z T : Scheme} (p : Y ⟶ Z) [IsIso (pushforwardUnit p)]
    (L : Line Y) (neg : Y ⟶ Y) (hneg : neg ≫ neg = 𝟙 Y)
    (z : Z ⟶ Y) (hz : z ≫ p = 𝟙 Z) (N : NormalizedInversion L neg z)
    (j : T ⟶ Y) (hj : j ≫ neg = j) :
    let e := fixedLineAction L neg j hj N.iso
    e ≪≫ e = Iso.refl _ := by
  dsimp only
  let a : L.module ≅ L.module := ((Scheme.Modules.pullbackId Y).app L.module).symm ≪≫
    (ModulesPullbackTriv.pc neg neg (𝟙 Y) hneg L.module).symm ≪≫
    (Scheme.Modules.pullback neg).mapIso N.iso ≪≫ N.iso
  have hz' : (Scheme.Modules.pullback z).map a.hom =
      (Scheme.Modules.pullback z).map (𝟙 L.module) := by
    rw [pullback_inversion_square L neg hneg N.iso z N.zero_fixed, N.normalized]
    exact ((Scheme.Modules.pullback z).map_id L.module).symm
  have ha := section_detects_line_maps p z hz L a.hom (𝟙 L.module) hz'
  apply Iso.ext
  rw [← pullback_inversion_square L neg hneg N.iso j hj]
  change (Scheme.Modules.pullback j).map a.hom = 𝟙 _
  rw [ha]
  exact (Scheme.Modules.pullback j).map_id L.module

private theorem conjugate_refl_iff {K : Type*} [Category K] {X Y : K}
    (e : X ≅ Y) (a : Y ≅ Y) : e ≪≫ a ≪≫ e.symm = Iso.refl X ↔ a = Iso.refl Y := by
  constructor
  · intro h
    have h' := congrArg Iso.hom h
    apply Iso.ext
    apply (cancel_epi e.hom).mp
    apply (cancel_mono e.inv).mp
    simpa only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
      Iso.hom_inv_id] using h'
  · rintro rfl
    rw [Iso.refl_trans, Iso.self_symm_id]

private theorem fixedLineAction_eq_pc {X Z : Scheme} (L : Line X) (n : X ⟶ X)
    (j : Z ⟶ X) (h : j ≫ n = j) (φ : (Scheme.Modules.pullback n).obj L.module ≅ L.module) :
    fixedLineAction L n j h φ =
      (ModulesPullbackTriv.pc j n j h L.module).symm ≪≫ (Scheme.Modules.pullback j).mapIso φ := by
  simp only [fixedLineAction, ModulesPullbackTriv.pc, Iso.trans_symm, Iso.trans_assoc] <;> rfl

/-- Conjugating an inversion lift by a line isomorphism conjugates its fixed action.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3, for the
fixed action; naturality of `Scheme.Modules.pullback` for the conjugation. -/
theorem fixedLineAction_changeLine {X Z : Scheme} (L M : Line X) (n : X ⟶ X)
    (j : Z ⟶ X) (h : j ≫ n = j) (e : L.module ≅ M.module)
    (φ : (Scheme.Modules.pullback n).obj M.module ≅ M.module) :
    fixedLineAction L n j h ((Scheme.Modules.pullback n).mapIso e ≪≫ φ ≪≫ e.symm) =
      (Scheme.Modules.pullback j).mapIso e ≪≫ fixedLineAction M n j h φ ≪≫
        ((Scheme.Modules.pullback j).mapIso e).symm := by
  let P := Scheme.Modules.pullback j
  let N := Scheme.Modules.pullback n
  let ψ := N.mapIso e ≪≫ φ ≪≫ e.symm
  let a := ModulesPullbackTriv.pc j n j h L.module
  let b := ModulesPullbackTriv.pc j n j h M.module
  refine (fixedLineAction_eq_pc L n j h ψ).trans
    (Eq.trans (b := P.mapIso e ≪≫ (b.symm ≪≫ P.mapIso φ) ≪≫ (P.mapIso e).symm) ?_ ?_)
  · apply Iso.ext
    change a.inv ≫ (P.mapIso ψ).hom =
      (P.mapIso e).hom ≫ (b.inv ≫ (P.mapIso φ).hom) ≫ (P.mapIso e).inv
    simp only [ψ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      CategoryTheory.Functor.map_comp, Category.assoc]
    exact ModulesPullbackTriv.pc_inv_naturality_assoc j n j h e.hom _
  · exact congrArg (fun s : P.obj M.module ≅ P.obj M.module ↦ P.mapIso e ≪≫ s ≪≫ (P.mapIso e).symm)
      (fixedLineAction_eq_pc M n j h φ).symm

private theorem fixedLineAction_pullback_eq_refl_iff {X Y Z : Scheme} (L : Line X)
    (n : X ⟶ X) (i : Y ⟶ Y) (f : Y ⟶ X) (hf : i ≫ f = f ≫ n)
    (k : Z ⟶ Y) (hk : k ≫ i = k) (hj : (k ≫ f) ≫ n = k ≫ f)
    (φ : (Scheme.Modules.pullback n).obj L.module ≅ L.module) :
    let φ' := ModulesPullbackTriv.pc i f (f ≫ n) hf L.module ≪≫
      (ModulesPullbackTriv.pc f n (f ≫ n) rfl L.module).symm ≪≫ (Scheme.Modules.pullback f).mapIso φ
    fixedLineAction (L.pullback f) i k hk φ' = Iso.refl _ ↔
      fixedLineAction L n (k ≫ f) hj φ = Iso.refl _ := by
  intro φ'
  let j := k ≫ f
  let M := L.module
  let N := (Scheme.Modules.pullback n).obj M
  let P := Scheme.Modules.pullback k
  let a := ModulesPullbackTriv.pc k i k hk ((Scheme.Modules.pullback f).obj M)
  let b := ModulesPullbackTriv.pc i f (f ≫ n) hf M
  let c := ModulesPullbackTriv.pc f n (f ≫ n) rfl M
  have hd : k ≫ f ≫ n = j := (Category.assoc k f n).symm.trans hj
  let d := ModulesPullbackTriv.pc k (f ≫ n) j hd M
  let e := ModulesPullbackTriv.pc k f j rfl N
  let g := ModulesPullbackTriv.pc k f j rfl M
  let p := ModulesPullbackTriv.pc j n j hj M
  have hab : P.map b.hom ≫ d.hom = a.hom ≫ g.hom :=
    ModulesPullbackTriv.pc_assoc k i f k (f ≫ n) j hk hf hd rfl M
  have hce : P.map c.hom ≫ d.hom = e.hom ≫ p.hom :=
    ModulesPullbackTriv.pc_assoc k f n j (f ≫ n) j rfl rfl hd hj M
  have hab' : a.inv ≫ P.map b.hom = g.hom ≫ d.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, hab, Iso.inv_hom_id_assoc]
  have hce' : d.inv ≫ P.map c.inv ≫ e.hom = p.inv := by
    apply (cancel_mono p.hom).mp
    rw [Category.assoc, Category.assoc, ← hce, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  have heq : fixedLineAction (L.pullback f) i k hk φ' =
      g ≪≫ fixedLineAction L n j hj φ ≪≫ g.symm := by
    refine (fixedLineAction_eq_pc (L.pullback f) i k hk φ').trans
      (Eq.trans (b := g ≪≫ (p.symm ≪≫ (Scheme.Modules.pullback j).mapIso φ) ≪≫ g.symm) ?_ ?_)
    · apply Iso.ext
      change a.inv ≫ P.map (b ≪≫ c.symm ≪≫ (Scheme.Modules.pullback f).mapIso φ).hom =
        g.hom ≫ (p.inv ≫ (Scheme.Modules.pullback j).map φ.hom) ≫ g.inv
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, CategoryTheory.Functor.map_comp,
        Category.assoc]
      apply (cancel_mono g.hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [ModulesPullbackTriv.pc_naturality (M := N) (M' := M) k f j rfl φ.hom,
        reassoc_of% hab', reassoc_of% hce']
    · exact congrArg (fun s : (Scheme.Modules.pullback j).obj M ≅ _ ↦ g ≪≫ s ≪≫ g.symm)
        (fixedLineAction_eq_pc L n j hj φ).symm
  rw [heq]
  exact conjugate_refl_iff g (fixedLineAction L n j hj φ)

private theorem fixedLineAction_comp_eq_refl_iff {X Y Z : Scheme} (L : Line X)
    (n : X ⟶ X) (j : Y ⟶ X) (hj : j ≫ n = j) (k : Z ⟶ Y)
    (p : Z ⟶ X) (hp : k ≫ j = p) (h : p ≫ n = p)
    (φ : (Scheme.Modules.pullback n).obj L.module ≅ L.module) :
    fixedLineAction L n p h φ = Iso.refl _ ↔
      (Scheme.Modules.pullback k).mapIso (fixedLineAction L n j hj φ) = Iso.refl _ := by
  subst p
  let f := k ≫ j
  let M := L.module
  let e := ModulesPullbackTriv.pc k j f rfl M
  let a := ModulesPullbackTriv.pc k j f rfl ((Scheme.Modules.pullback n).obj M)
  let b := ModulesPullbackTriv.pc j n j hj M
  let c := ModulesPullbackTriv.pc f n f h M
  let P := Scheme.Modules.pullback k
  have hab : P.map b.hom ≫ e.hom = a.hom ≫ c.hom :=
    ModulesPullbackTriv.pc_assoc k j n f j f rfl hj rfl h M
  have hab' : P.map b.inv ≫ a.hom = e.hom ≫ c.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← hab, ← Functor.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have heq : P.mapIso (fixedLineAction L n j hj φ) =
      e ≪≫ fixedLineAction L n f h φ ≪≫ e.symm := by
    calc
      _ = P.mapIso (b.symm ≪≫ (Scheme.Modules.pullback j).mapIso φ) :=
        congrArg (fun s : (Scheme.Modules.pullback j).obj M ≅ _ ↦ P.mapIso s)
          (fixedLineAction_eq_pc L n j hj φ)
      _ = e ≪≫ (c.symm ≪≫ (Scheme.Modules.pullback f).mapIso φ) ≪≫ e.symm := by
        apply Iso.ext
        change P.map (b.inv ≫ (Scheme.Modules.pullback j).map φ.hom) =
          e.hom ≫ (c.inv ≫ (Scheme.Modules.pullback f).map φ.hom) ≫ e.inv
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        apply (cancel_mono e.hom).mp
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [ModulesPullbackTriv.pc_naturality k j f rfl φ.hom, reassoc_of% hab']
      _ = _ := congrArg (fun s ↦ e ≪≫ s ≪≫ e.symm) (fixedLineAction_eq_pc L n f h φ).symm
  rw [heq]
  exact (conjugate_refl_iff e (fixedLineAction L n f h φ)).symm

private theorem relativeInv_left {R : Type} [CommRing R] {X T : Scheme}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f) :
    (L.inv t x).1 = x.1 ≫ Polarisation.negMor f L := by
  have hx : schemeHomOverComp x.1 x.2 (Polarisation.idPt f) = x :=
    Subtype.ext (Category.comp_id _)
  have h := WeilModuliU2LSteps.inv_natural L f t x.1 x.2 (Polarisation.idPt f)
  rw [hx] at h
  exact congrArg Subtype.val h.symm

private theorem chartComparison_neg_zero
    {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B} (D : AffineFamily C U)
    (w : U) (hC : IsMonHom (C.fibreIso w.val).hom) :
    let V := (boundary_g34_universalFamily.univ w.val).X
    let g := (C.objIso w.val).inv.left ≫ D.fibre w
    ι[V].left ≫ g = g ≫ Polarisation.negMor D.X.f D.X.L ∧
      η[V].left ≫ g = (D.q w).left ≫ (D.X.L.one (𝟙 _)).1 := by
  let V := (boundary_g34_universalFamily.univ w.val).X
  let P := C.obj w.val
  let e := C.fibreIso w.val
  let j := (C.objIso w.val).inv
  letI : IsMonHom e.hom := hC
  letI : Group (SchemeHomOver (𝟙 CSpec) P.f) := P.L.pointGroup (𝟙 CSpec)
  let q := D.q w
  letI : Group (SchemeHomOver (𝟙 CSpec ≫ q.left) D.X.f) :=
    D.X.L.pointGroup (𝟙 CSpec ≫ q.left)
  let u : ComplexPoint V →* ComplexPoint (b1_complexFiber C.family (C.lift w.val)).total :=
    MonoidHom.mk' (fun x ↦ x ≫ e.inv) (fun x y ↦ MonObj.mul_comp x y e.inv)
  let v : ComplexPoint (b1_complexFiber C.family (C.lift w.val)).total →*
      SchemeHomOver (𝟙 CSpec) P.f :=
    MonoidHom.mk' (fun x ↦ ⟨(Point.map (C.toFramed w.val).hom x).left,
      (Point.map (C.toFramed w.val).hom x).w⟩) (coverToFramed_map_mul_aux C w.val)
  let F := v.comp u
  have he : e.inv ≫ (C.toFramed w.val).hom = j := by
    change e.inv ≫ e.hom ≫ j = j
    rw [e.inv_hom_id_assoc]
  have hF (x : ComplexPoint V) : (F x).1 = x.left ≫ j.left := by
    change ((x ≫ e.inv) ≫ (C.toFramed w.val).hom).left = _
    rw [Category.assoc, he]
    rfl
  let negP : Over.mk P.f ⟶ Over.mk P.f :=
    Over.homMk (Polarisation.negMor P.f P.L) (Polarisation.negMor_over P.f P.L)
  letI : IsIntegral V.left := (boundary_g34_universalFamily.univ w.val).integral
  letI : Smooth V.hom := (boundary_g34_universalFamily.univ w.val).smooth
  letI : IsProper P.f := P.bundle.proper
  letI : IsSeparated (Over.mk (C.obj w.val).f).hom := inferInstanceAs (IsSeparated P.f)
  have hneg : ι[V] ≫ j = j ≫ negP := by
    apply HodgeLean.Foundations.Curves.complexPoint_hom_ext
    intro x
    apply Over.OverMorphism.ext
    have h := congrArg Subtype.val (map_inv F x)
    change (F x⁻¹).1 = (P.L.inv (𝟙 CSpec) (F x)).1 at h
    rw [hF, relativeInv_left, hF] at h
    change (x ≫ (ι[V] ≫ j)).left = (x ≫ (j ≫ negP)).left
    rw [← Category.assoc x ι[V] j, ← Category.assoc x j negP,
      GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
    exact h
  have fibreNeg (s : CSpec ⟶ Spec D.S) (hpb : IsPullback (D.fibre w) P.f D.X.f s)
      (hmul : ∀ {T : Scheme} (t : T ⟶ CSpec) (a b : SchemeHomOver t P.f),
        (P.L.mul t a b).1 ≫ D.fibre w =
          (D.X.L.mul (t ≫ s)
            ⟨a.1 ≫ D.fibre w, by rw [Category.assoc, hpb.w, ← Category.assoc, a.2]⟩
            ⟨b.1 ≫ D.fibre w, by rw [Category.assoc, hpb.w, ← Category.assoc, b.2]⟩).1) :
      Polarisation.negMor P.f P.L ≫ D.fibre w =
        D.fibre w ≫ Polarisation.negMor D.X.f D.X.L := by
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective s
    exact WeilModuliU2LSteps.negMor_comp_of_isGroupPullback ψ.hom D.X.L P.L ⟨hpb, hmul⟩
  have hd := fibreNeg q.left (D.fibre_pullback w) (D.fibre_mul w)
  let W : SchemeHomOver (𝟙 CSpec) P.f →* SchemeHomOver (𝟙 CSpec ≫ q.left) D.X.f :=
    MonoidHom.mk' (fun x ↦ ⟨x.1 ≫ D.fibre w, by
      rw [Category.assoc, (D.fibre_pullback w).w, ← Category.assoc, x.2]⟩)
      (fun x y ↦ Subtype.ext (D.fibre_mul w (𝟙 CSpec) x y))
  have hz := congrArg Subtype.val (map_one (W.comp F))
  change (F 1).1 ≫ D.fibre w = (D.X.L.one (𝟙 CSpec ≫ q.left)).1 at hz
  have hz₀ : (1 : ComplexPoint V) = η[V] := (MonObj.one_eq_one (M := V)).symm
  rw [hF, hz₀] at hz
  have hq := congrArg Subtype.val (D.X.L.one_natural (𝟙 _) (𝟙 CSpec ≫ q.left) q.left
    ((Category.comp_id _).trans (Category.id_comp _).symm))
  change q.left ≫ (D.X.L.one (𝟙 _)).1 = (D.X.L.one (𝟙 CSpec ≫ q.left)).1 at hq
  constructor
  · change ι[V].left ≫ (j.left ≫ D.fibre w) = _
    rw [← Category.assoc, show ι[V].left ≫ j.left = j.left ≫ Polarisation.negMor P.f P.L from
      congrArg Over.Hom.left hneg, Category.assoc, hd, ← Category.assoc]
  · exact (Category.assoc _ _ _).symm.trans (hz.trans hq.symm)

theorem graphSigns_of_chartHalfPeriodAction_aux
    {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}
    {D : AffineFamily C U} {E : SymmetricFamily D}
    (A : HalfPeriodAction E) (w : U) (hC : IsMonHom (C.fibreIso w.val).hom) :
    GraphSigns w.val (C.transportedLine w.val) (fun l ↦
      Point.evaluate ⊤ (frameScalar A.action ⊤ : Γ(E.family.twoTorsion.left, ⊤))
        (A.lift l w)) := by
  let V := (boundary_g34_universalFamily.univ w.val).X
  let i := ι[V].left
  let z := η[V].left
  let D' := E.family
  let g := (C.objIso w.val).inv.left ≫ D'.fibre w
  let n' := Polarisation.negMor D'.X.f D'.X.L
  let z' := (D'.X.L.one (𝟙 _)).1
  let L := lineOfInvertible D'.X.pol_isInvertible
  let M := C.transportedLine w.val
  obtain ⟨hn', hz'⟩ := chartComparison_neg_zero D' w hC
  obtain ⟨e⟩ := D'.line w
  let β : M.module ≅ (L.pullback g).module :=
    (Scheme.Modules.pullback (C.objIso w.val).inv.left).mapIso e.symm ≪≫
      (Scheme.Modules.pullbackComp (C.objIso w.val).inv.left (D'.fibre w)).app L.module
  let φ := ModulesPullbackTriv.pc i g (g ≫ n') hn' L.module ≪≫
    (ModulesPullbackTriv.pc g n' (g ≫ n') rfl L.module).symm ≪≫
    (Scheme.Modules.pullback g).mapIso E.inversion.iso
  let ψ := (Scheme.Modules.pullback i).mapIso β ≪≫ φ ≪≫ β.symm
  have haction (k : CSpec ⟶ V.left) (hk : k ≫ i = k) (hg : (k ≫ g) ≫ n' = k ≫ g) :
      fixedLineAction M i k hk ψ = Iso.refl _ ↔
        fixedLineAction L n' (k ≫ g) hg E.inversion.iso = Iso.refl _ := by
    have hline := fixedLineAction_changeLine M (L.pullback g) i k hk β φ
    change fixedLineAction M i k hk ψ = _ at hline
    rw [hline]
    exact (conjugate_refl_iff ((Scheme.Modules.pullback k).mapIso β)
      (fixedLineAction (L.pullback g) i k hk φ)).trans
        (fixedLineAction_pullback_eq_refl_iff L n' i g hn' k hk hg E.inversion.iso)
  have hz : z ≫ i = z := congrArg Over.Hom.left (GrpObj.one_inv (G := V))
  have hnormal : fixedLineAction M i z hz ψ = Iso.refl _ := by
    apply (haction z hz (by rw [hz', Category.assoc, E.inversion.zero_fixed])).2
    apply (fixedLineAction_comp_eq_refl_iff L n' z' E.inversion.zero_fixed
      (D'.q w).left (z ≫ g) hz'.symm (by rw [hz', Category.assoc, E.inversion.zero_fixed])
      E.inversion.iso).2
    rw [E.inversion.normalized, Functor.mapIso_refl]
  refine ⟨⟨ψ, hz, hnormal⟩, ?_⟩
  intro l
  let p := (graphPeriodPoint w.val ((2 : ℝ)⁻¹) l).left
  let T := E.family.twoTorsion
  let x : ComplexPoint T := A.lift l w
  let j := RelativeGroupLawKernel.kerι D'.X.L 2
  have hscalar := pullback_scalarActionIso_eq_refl_iff_evaluate (T := T) (L.pullback j) A.action x
  have hp : x.left ≫ j = p ≫ g := A.identifies w l
  have hj : (x.left ≫ j) ≫ n' = x.left ≫ j := by rw [Category.assoc, A.fixed]
  have hfix : p ≫ i = p := by
    have hq : (D'.q w).left ≫ D'.s = 𝟙 CSpec := (D'.q w).w
    haveI : Mono (D'.q w).left := ⟨fun a b h ↦ by
      have h' := congrArg (· ≫ D'.s) h
      rw [Category.assoc, Category.assoc, hq] at h'
      exact (Category.comp_id a).symm.trans (h'.trans (Category.comp_id b))⟩
    haveI : Mono (D'.fibre w) :=
      PullbackCone.mono_fst_of_is_pullback_of_mono (D'.fibre_pullback w).isLimit
    apply (cancel_mono g).mp
    rw [Category.assoc, hn', ← Category.assoc, ← hp, hj]
  refine ⟨hfix, ?_, ?_⟩
  · exact sq_eq_one_iff.mp (A.squares x)
  · change fixedLineAction M i p hfix ψ = Iso.refl _ ↔ _
    refine (haction p hfix (by rw [← hp, hj])).trans ?_
    refine (fixedLineAction_comp_eq_refl_iff L n' j A.fixed x.left (p ≫ g) hp
      (by rw [← hp, hj]) E.inversion.iso).trans ?_
    rw [A.action_eq]
    exact hscalar

private theorem graphThetaFactor_neg (m : B) (l : Λ) (z : b5_V Λ (filtration m)) :
    b5_factor Λ (filtration m) (graphPolarization_weightOne m)
      (weil_period_E (weil_period_diag 3 1)) (-l) (-z) =
    b5_factor Λ (filtration m) (graphPolarization_weightOne m)
      (weil_period_E (weil_period_diag 3 1)) l z := by
  simp only [b5_factor, b5_chi, b5_refinement, b5_H, map_neg, Finsupp.neg_apply,
    LinearMap.neg_apply, neg_mul_neg, neg_neg]

private theorem graphGauge_neg (m : B) (z : Fin 4 ⊕ Fin 4 → ℂ) :
    graphPolarizationGauge m (-z) = graphPolarizationGauge m z := by
  let t := b5_lift Λ (filtration m) (graphPolarization_weightOne m) (graphThetaCoordinates m z)
  have h : -graphQuotientLift z - -t = -(graphQuotientLift z - t) := by abel
  simp only [t] at h
  simp only [graphPolarizationGauge, map_neg, LinearMap.neg_apply, h, neg_neg]

theorem exists_graphFrame_negation_matrix_aux (m : B) :
    let c := graphCubeFrameAt m
    let w : c.domain := ⟨m, c.center_mem⟩
    ∃ T : (Fin (c.n + 1) → ℂ) ≃ₗ[ℂ] (Fin (c.n + 1) → ℂ),
      (∀ v, T (T v) = v) ∧ ∀ z, T (c.values (w, z)) = c.values (w, -z) := by
  let c := graphCubeFrameAt m
  let w : c.domain := ⟨m, c.center_mem⟩
  let S := b5_sections Λ (filtration m) (graphPolarization_weightOne m)
    (weil_period_E (weil_period_diag 3 1)) 3
  let b : Module.Basis (Fin (c.n + 1)) ℂ S := c.basis w
  let J : S →ₗ[ℂ] S :=
    { toFun := fun f ↦ ⟨fun z ↦ f.val (-z), by
        refine ⟨f.property.1.comp differentiable_id.neg, ?_⟩
        intro l z
        let period := b5_lattice Λ (filtration m)
        have hadd : -(z + period l) = -z + period (-l) :=
          (neg_add z (period l)).trans (congrArg (-z + ·) (period.map_neg l).symm)
        exact (congrArg f.val hadd).trans ((f.property.2 (-l) (-z)).trans
          (congrArg (fun a : ℂ ↦ a ^ 3 * f.val (-z)) (graphThetaFactor_neg m l z)))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hJ (f : S) : J (J f) = f := by
    apply Subtype.ext
    funext z
    exact congrArg f.val (neg_neg z)
  let coords : (Fin (c.n + 1) → ℂ) ≃ₗ[ℂ] (S →ₗ[ℂ] ℂ) := b.constr ℂ
  let dualNeg : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] (S →ₗ[ℂ] ℂ) :=
    { toFun := fun f ↦ f.comp J
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  let T := coords.symm.toLinearMap.comp (dualNeg.comp coords.toLinearMap)
  have hT (v : Fin (c.n + 1) → ℂ) : T (T v) = v := by
    apply coords.injective
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact LinearMap.ext fun f ↦ congrArg (coords v) (hJ f)
  refine ⟨LinearEquiv.ofInvolutive T hT, hT, ?_⟩
  intro z
  let eval (y : Fin 4 ⊕ Fin 4 → ℂ) : S →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ graphPolarizationGauge m y ^ 3 * f.val (graphThetaCoordinates m y)
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun a f ↦ mul_left_comm _ a _ }
  have heval (y : Fin 4 ⊕ Fin 4 → ℂ) : coords (c.values (w, y)) = eval y := by
    apply b.ext
    intro i
    rw [show coords (c.values (w, y)) (b i) = c.values (w, y) i from b.constr_basis ℂ _ i]
    exact graphCubeFrameAt_evaluation m w y i
  change T (c.values (w, z)) = c.values (w, -z)
  apply coords.injective
  simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, heval]
  apply LinearMap.ext
  intro f
  change graphPolarizationGauge m z ^ 3 * f.val (-graphThetaCoordinates m z) =
    graphPolarizationGauge m (-z) ^ 3 * f.val (graphThetaCoordinates m (-z))
  rw [graphGauge_neg, map_neg]

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem linearProj_hom_eq_linMap {d : ℕ}
    (e : CoordinateSpace d ≃ₗ[ℂ] CoordinateSpace d)
    (hu : IsUnit (LinearMap.toMatrix' e.toLinearMap)) :
    (s2e_linearProjIso e).hom = ProjSpace.linMap ℂ d (LinearMap.toMatrix' e.toLinearMap) hu := by
  have h : s2e_gradedLinearSubstitution e =
      ProjSpace.linSubst ℂ d (LinearMap.toMatrix' e.toLinearMap) := by
    exact GradedRingHom.ext fun p ↦ rfl
  unfold s2e_linearProjIso ProjSpace.linMap
  cases h
  rfl

private theorem twisting_comparison_inv (d : ℕ) :
    (ProjSpace.projectiveSpaceIso ℂ d).inv =
      (s2_polynomialProjectiveSpaceIso ℂ (Fin (d + 1))).hom := by
  change ProjSpace.projectiveSpaceComparison ℂ d = _
  apply pullback.hom_ext
  · exact (ProjSpace.projectiveSpaceComparison_toBase ℂ d).trans
      (s2_polynomialProjectiveSpaceIso_toBase ℂ (Fin (d + 1))).symm
  · refine (ProjSpace.projectiveSpaceComparison_snd ℂ d).trans
      (Eq.trans ?_ (s2_polynomialProjectiveSpaceIso_snd ℂ (Fin (d + 1))).symm)
    have h : @ProjSpace.mvMapGraded (ULift.{0} ℤ) _ ℂ _ (ProjSpace.integerCoefficientAlgebra ℂ) d =
        s2_polynomialIntegralCoordinates ℂ (Fin (d + 1)) := by
      have hr : (@ProjSpace.mvMapGraded (ULift.{0} ℤ) _ ℂ _
          (ProjSpace.integerCoefficientAlgebra ℂ) d).toRingHom =
          (s2_polynomialIntegralCoordinates ℂ (Fin (d + 1))).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r
          change MvPolynomial.map _ (MvPolynomial.C r) =
            MvPolynomial.eval₂Hom _ _ (MvPolynomial.C r)
          rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
          rfl
        · intro i
          change MvPolynomial.map _ (MvPolynomial.X i) =
            s2_polynomialIntegralCoordinates ℂ (Fin (d + 1)) (MvPolynomial.X i)
          rw [MvPolynomial.map_X, s2_polynomialIntegralCoordinates_X]
      apply GradedRingHom.ext
      intro p
      exact DFunLike.congr_fun hr p
    unfold ProjSpace.map
    have hMap {g g' : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) (ULift.{0} ℤ)
        →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ}
        (heq : g = g') {hg : _} {hg' : _} : Proj.map g hg = Proj.map g' hg' := by
      subst g'
      rfl
    exact hMap h

private theorem twisting_point_chart {d : ℕ} (v : CoordinateSpace d) (hv : v ≠ 0)
    (i : Fin (d + 1)) (hi : v i ≠ 0) :
    (vectorToComplexPoint v hv).left ≫ (ProjSpace.projectiveSpaceIso ℂ d).hom =
      Spec.map (CommRingCat.ofHom (s2e_complexPolynomialChartEvaluation v (MvPolynomial.X i)
        (by simpa only [MvPolynomial.eval_X] using hi))) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X i)
          (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one := by
  apply (cancel_mono (ProjSpace.projectiveSpaceIso ℂ d).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, twisting_comparison_inv]
  have chart_eq (f g : MvPolynomial (Fin (d + 1)) ℂ)
      (hf : MvPolynomial.eval v f ≠ 0) (hg : MvPolynomial.eval v g ≠ 0)
      (hfd : f.IsHomogeneous 1) (hgd : g.IsHomogeneous 1) (h : f = g) :
      Spec.map (CommRingCat.ofHom (s2e_complexPolynomialChartEvaluation v f hf)) ≫
          Proj.awayι _ f hfd zero_lt_one =
        Spec.map (CommRingCat.ofHom (s2e_complexPolynomialChartEvaluation v g hg)) ≫
          Proj.awayι _ g hgd zero_lt_one := by
    subst g
    rfl
  let f := s2_polynomialIntegralCoordinates ℂ (Fin (d + 1)) (MvPolynomial.X i)
  have hf : MvPolynomial.eval v f ≠ 0 := by
    change MvPolynomial.eval v
      (s2_polynomialIntegralCoordinates ℂ (Fin (d + 1)) (MvPolynomial.X i)) ≠ 0
    rw [s2_polynomialIntegralCoordinates_X, MvPolynomial.eval_X]
    exact hi
  rw [← chart_eq f (MvPolynomial.X i) hf
    (by simpa only [MvPolynomial.eval_X] using hi)
    ((s2_polynomialIntegralCoordinates ℂ (Fin (d + 1))).map_mem
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) i)) (MvPolynomial.isHomogeneous_X ℂ i)
    (s2_polynomialIntegralCoordinates_X ℂ (Fin (d + 1)) i)]
  exact (s2e_complexPolynomialChartEvaluation_point v i hi).symm

private theorem twisting_appLE_top {Y Z : Scheme} (f : Y ⟶ Z)
    (h : ⊤ ≤ f ⁻¹ᵁ (⊤ : Z.Opens)) : f.appLE ⊤ ⊤ h = f.appTop :=
  (Scheme.Hom.app_eq_appLE (U := ⊤) f).symm

private theorem twisting_appLE_comp_top {W Y Z : Scheme} (f : W ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (hg : ⊤ ≤ g ⁻¹ᵁ U) (hfg : ⊤ ≤ (f ≫ g) ⁻¹ᵁ U) :
    (f ≫ g).appLE U ⊤ hfg = g.appLE U ⊤ hg ≫ f.appTop := by
  have hf : ⊤ ≤ f ⁻¹ᵁ (⊤ : Y.Opens) := le_rfl
  exact (Scheme.Hom.appLE_comp_appLE f g U ⊤ ⊤ hg hf).symm.trans
    (congrArg (fun m ↦ g.appLE U ⊤ hg ≫ m) (twisting_appLE_top f hf))

private theorem twisting_away_section {d : ℕ} (i : Fin (d + 1)) :
    let G := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ
    let f : MvPolynomial (Fin (d + 1)) ℂ := MvPolynomial.X i
    let U := Proj.basicOpen G f
    let a := Proj.awayι G f (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one
    ∀ h : ⊤ ≤ a ⁻¹ᵁ U,
      Proj.awayToSection G f ≫ a.appLE U ⊤ h = (Scheme.ΓSpecIso _).inv := by
  dsimp only
  intro h
  let G := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ
  let f : MvPolynomial (Fin (d + 1)) ℂ := MvPolynomial.X i
  let U := Proj.basicOpen G f
  let b := Proj.basicOpenIsoSpec G f (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one
  change Proj.awayToSection G f ≫ (b.inv ≫ U.ι).appLE U ⊤ h = _
  have htop : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  rw [twisting_appLE_comp_top b.inv U.ι U U.ι_preimage_self.ge h, htop]
  have hb : b.hom.appTop =
      (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection G f ≫ U.topIso.inv :=
    Proj.basicOpenToSpec_app_top G f
  apply (cancel_epi (Scheme.ΓSpecIso _).hom).mp
  rw [Iso.hom_inv_id]
  calc
    _ = ((Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection G f ≫ U.topIso.inv) ≫ b.inv.appTop := by
      simp only [Category.assoc]
    _ = (b.inv ≫ b.hom).appTop := by rw [← hb, Scheme.Hom.comp_appTop]
    _ = 𝟙 _ := by rw [Iso.inv_hom_id, Scheme.Hom.id_appTop]

private theorem twisting_presentation_coordinate {d : ℕ} {M : (CSpec).Modules}
    {f : CSpec ⟶ CSpec} (P : M.ProjPresentation f d)
    (v : CoordinateSpace d) (hv : v ≠ 0)
    (hP : P.toProj = (vectorToComplexPoint v hv).left ≫ (ProjSpace.projectiveSpaceIso ℂ d).hom)
    (i : Fin (d + 1)) (hi : v i ≠ 0) :
    (⊤ : (CSpec).Opens) ≤ P.toProj ⁻¹ᵁ ProjSpace.standardOpen ℂ d i ∧
      ∀ k, P.σ k = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (v k * (v i)⁻¹) • P.σ i := by
  let G := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ
  have hXi : MvPolynomial.eval v (MvPolynomial.X i) ≠ 0 := by
    simpa only [MvPolynomial.eval_X] using hi
  let E := CommRingCat.ofHom
    (s2e_complexPolynomialChartEvaluation v (MvPolynomial.X i) hXi)
  let U := ProjSpace.standardOpen ℂ d i
  let a := Proj.awayι G (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one
  have ha : ⊤ ≤ a ⁻¹ᵁ U := by
    let b := Proj.basicOpenIsoSpec G (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one
    change ⊤ ≤ (b.inv ≫ U.ι) ⁻¹ᵁ U
    rw [Scheme.Hom.comp_preimage, U.ι_preimage_self]
    exact le_rfl
  have he : P.toProj = Spec.map E ≫ a :=
    hP.trans (twisting_point_chart v hv i hi)
  have ht : ⊤ ≤ P.toProj ⁻¹ᵁ U := by
    rw [he, Scheme.Hom.comp_preimage, top_le_iff.mp ha]
    exact le_rfl
  refine ⟨ht, fun k ↦ ?_⟩
  have hApp : Proj.awayToSection G (MvPolynomial.X i) ≫ P.toProj.appLE U ⊤ ht =
      E ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
    have h₁ : ∀ (q : CSpec ⟶ ProjC[d]) (hq : q = Spec.map E ≫ a)
        (hu : ⊤ ≤ q ⁻¹ᵁ U),
        Proj.awayToSection G (MvPolynomial.X i) ≫ q.appLE U ⊤ hu =
          E ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
      intro q hq hu
      subst q
      have haSec : Proj.awayToSection G (MvPolynomial.X i) ≫ a.appLE U ⊤ ha =
          (Scheme.ΓSpecIso _).inv := twisting_away_section i ha
      rw [twisting_appLE_comp_top (Spec.map E) a U ha hu, ← Category.assoc, haSec,
        ← Scheme.ΓSpecIso_inv_naturality]
    exact h₁ P.toProj he ht
  have hVal := ConcreteCategory.congr_hom hApp (ProjSpace.ratio ℂ d i k)
  have hEval : E (ProjSpace.ratio ℂ d i k) = v k * (v i)⁻¹ := by
    change s2e_complexPolynomialChartEvaluation v (MvPolynomial.X i) hXi
      (HomogeneousLocalization.Away.mk G (MvPolynomial.isHomogeneous_X ℂ i) 1
        (MvPolynomial.X k) (by simpa only [one_smul] using ProjSpace.X_mem_one ℂ d k)) = _
    simpa only [MvPolynomial.eval_X, pow_one] using
      s2e_complexPolynomialChartEvaluation_mk v (MvPolynomial.X i) hXi
        (MvPolynomial.isHomogeneous_X ℂ i) 1 (MvPolynomial.X k)
        (by simpa only [one_mul] using MvPolynomial.isHomogeneous_X ℂ k)
  change P.toProj.appLE U ⊤ ht (Proj.awayToSection G (MvPolynomial.X i)
      (ProjSpace.ratio ℂ d i k)) =
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (E (ProjSpace.ratio ℂ d i k)) at hVal
  rw [hEval] at hVal
  have hh := P.app_ratio_smul i k
  -- Restrict the ratio equation to the whole source of the point.
  have hh' := congrArg (fun s ↦ M.presheaf.map (homOfLE ht).op s) hh
  have hres (s : Γ(M, ⊤)) :
      M.presheaf.map (homOfLE ht).op
        (M.presheaf.map (homOfLE (le_top : P.toProj ⁻¹ᵁ U ≤ ⊤)).op s) = s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact ConcreteCategory.congr_hom (M.presheaf.map_id (Opposite.op ⊤)) s
  simp only [M.map_smul, hres] at hh'
  rw [← hVal]
  exact hh'.symm

private theorem twisting_fibre_identity_iff {d : ℕ} {M : (CSpec).Modules}
    {f : CSpec ⟶ CSpec} (P : M.ProjPresentation f d) (A : M ≅ M)
    (i : Fin (d + 1)) (hi : (⊤ : (CSpec).Opens) ≤ P.toProj ⁻¹ᵁ ProjSpace.standardOpen ℂ d i)
    (c : ℂ) (hA : A.hom.app ⊤ (P.σ i) = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c • P.σ i) :
    A = Iso.refl _ ↔ c = 1 := by
  have hframe (U : (CSpec).Opens) := P.frame i U (le_top.trans hi)
  constructor
  · intro h
    have hval : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv 1 := by
      apply (hframe ⊤).injective
      have hRestr : M.presheaf.map (𝟙 (Opposite.op ⊤)) (P.σ i) = P.σ i :=
        ConcreteCategory.congr_hom (M.presheaf.map_id (Opposite.op ⊤)) (P.σ i)
      simp only [homOfLE_refl, op_id, hRestr]
      simpa only [h, Iso.refl_hom, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply,
        map_one, one_smul, eq_comm] using hA
    exact (ConcreteCategory.bijective_of_isIso _).injective hval
  · intro h
    have hσ : A.hom.app ⊤ (P.σ i) = P.σ i := by
      simpa only [h, map_one, one_smul] using hA
    apply Iso.ext
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    obtain ⟨r, rfl⟩ := (hframe U).surjective s
    have hn := ConcreteCategory.congr_hom
      (A.hom.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op) (P.σ i)
    simp only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app,
      Opposite.unop_op, hσ] at hn
    simp only [Scheme.Modules.Hom.app_smul, Iso.refl_hom, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply, hn]

private theorem fixedLineAction_app_pullbackSection {Y : Scheme} (L : Line Y)
    (neg : Y ⟶ Y) (p : CSpec ⟶ Y) (hp : p ≫ neg = p)
    (φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module)
    (s : Γ(L.module, ⊤)) :
    (fixedLineAction L neg p hp φ).hom.app ⊤ (Scheme.Modules.pullbackLocalSection p s) =
      Scheme.Modules.pullbackLocalSection p
        (φ.hom.app ⊤ (Scheme.Modules.pullbackLocalSection neg s)) := by
  have hcomp :
      ((Scheme.Modules.pullbackComp p neg).inv.app L.module).app ⊤
          (Scheme.Modules.pullbackLocalSection (p ≫ neg) s) =
        Scheme.Modules.pullbackLocalSection p (Scheme.Modules.pullbackLocalSection neg s) :=
    ConcreteCategory.congr_hom
      (Scheme.Modules.unit_app_comp_pullbackComp_inv p neg L.module ⊤) s
  have hcongr {q r : CSpec ⟶ Y} (h : q = r) :
      ((Scheme.Modules.pullbackCongr h).inv.app L.module).app ⊤
          (Scheme.Modules.pullbackLocalSection r s) = Scheme.Modules.pullbackLocalSection q s := by
    cases h
    exact ConcreteCategory.id_apply
      (X := Γ((Scheme.Modules.pullback q).obj L.module, ⊤))
      (Scheme.Modules.pullbackLocalSection q s)
  change ((Scheme.Modules.pullback p).map φ.hom).app ⊤
    (((Scheme.Modules.pullbackComp p neg).inv.app L.module).app ⊤
      (((Scheme.Modules.pullbackCongr hp).inv.app L.module).app ⊤
        (Scheme.Modules.pullbackLocalSection p s))) = _
  rw [hcongr hp, hcomp]
  exact (Scheme.Modules.pullbackLocalSection_app p φ.hom
    (Scheme.Modules.pullbackLocalSection neg s)).symm

open scoped BigOperators in
private theorem twisting_pullback_point_smul_sum {X : Over CSpec} {L : Line X.left}
    (p : ComplexPoint X) {Index : Type*} (s : Finset Index) (c : Γ(CSpec, ⊤))
    (a : Index → Γ(CSpec, ⊤)) (v : Index → Γ(L.module, ⊤)) :
    let pull : Γ(L.module, ⊤) → Γ((L.pullback p.left).module, ⊤) :=
      Scheme.Modules.pullbackLocalSection p.left
    pull (X.hom.appTop c • ∑ k ∈ s, X.hom.appTop (a k) • v k) =
      c • ∑ k ∈ s, a k • pull (v k) := by
  intro pull
  have hpBase : p.left ≫ X.hom = 𝟙 CSpec := p.w
  have hBase : X.hom.appTop ≫ p.left.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hpBase, Scheme.Hom.id_appTop]
  have hCoeff (r : Γ(CSpec, ⊤)) : p.left.appTop (X.hom.appTop r) = r :=
    ConcreteCategory.congr_hom hBase r
  have hSmul (r : Γ(CSpec, ⊤)) (t : Γ(L.module, ⊤)) :
      pull (X.hom.appTop r • t) = r • pull t := by
    calc
      _ = p.left.appTop (X.hom.appTop r) • pull t :=
        Scheme.Modules.pullbackLocalSection_smul p.left (X.hom.appTop r) t
      _ = _ := congrArg (fun b : Γ(CSpec, ⊤) ↦ b • pull t) (hCoeff r)
  have hSum (t : Index → Γ(L.module, ⊤)) : pull (∑ k ∈ s, t k) = ∑ k ∈ s, pull (t k) :=
    Scheme.Modules.pullbackLocalSection_sum p.left s t
  rw [hSmul, hSum]
  exact congrArg (fun t : Γ((L.pullback p.left).module, ⊤) ↦ c • t)
    (Finset.sum_congr rfl fun k _ ↦ hSmul (a k) (v k))

open scoped BigOperators in
private theorem twisting_eigenpoint_action {X : Over CSpec} {L : Line X.left} {d : ℕ}
    (P : L.module.ProjPresentation X.hom d) (neg : X.left ⟶ X.left)
    (φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module)
    (e : CoordinateSpace d ≃ₗ[ℂ] CoordinateSpace d) (c : ℂ)
    (hφ : ∀ i, φ.hom.app ⊤ (Scheme.Modules.pullbackLocalSection neg (P.σ i)) =
      X.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) •
        ∑ k, X.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
          (LinearMap.toMatrix' e.toLinearMap i k)) • P.σ k)
    (p : ComplexPoint X) (hp : p.left ≫ neg = p.left)
    (v : CoordinateSpace d) (hv : v ≠ 0) (eig : ℂ) (hEig : e v = eig • v)
    (hP : p.left ≫ P.toProj =
      (vectorToComplexPoint v hv).left ≫ (ProjSpace.projectiveSpaceIso ℂ d).hom) :
    fixedLineAction L neg p.left hp φ = Iso.refl _ ↔ c * eig = 1 := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero v hv
  obtain ⟨Q, hQσ, hQ⟩ := P.exists_projPresentation_pullback_sigma_eq_toProj_eq p.left
  change ∀ k, Q.σ k = Scheme.Modules.pullbackLocalSection p.left (P.σ k) at hQσ
  obtain ⟨hChart, hσ⟩ := twisting_presentation_coordinate Q v hv (hQ.trans hP) i hi
  apply twisting_fibre_identity_iff Q _ i hChart (c * eig)
  let κ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
  have hMat :
      (∑ k, LinearMap.toMatrix' e.toLinearMap i k * (v k * (v i)⁻¹)) = eig := by
    have hEntry : (∑ k, LinearMap.toMatrix' e.toLinearMap i k * v k) = e v i :=
      congrFun (LinearMap.toMatrix'_mulVec e.toLinearMap v) i
    simp only [← mul_assoc, ← Finset.sum_mul, hEntry, hEig]
    change (eig * v i) * (v i)⁻¹ = eig
    rw [mul_assoc, mul_inv_cancel₀ hi, mul_one]
  have hSum : (∑ k, κ (LinearMap.toMatrix' e.toLinearMap i k) • Q.σ k) =
      κ eig • Q.σ i := by
    calc
      _ = ∑ k, κ (LinearMap.toMatrix' e.toLinearMap i k * (v k * (v i)⁻¹)) • Q.σ i :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hσ k, smul_smul, ← map_mul]
      _ = _ := by rw [← Finset.sum_smul, ← map_sum, hMat]
  let pull (s : Γ(L.module, ⊤)) : Γ((L.pullback p.left).module, ⊤) :=
    Scheme.Modules.pullbackLocalSection p.left s
  have hPull : pull (φ.hom.app ⊤ (Scheme.Modules.pullbackLocalSection neg (P.σ i))) =
      κ c • ∑ k, κ (LinearMap.toMatrix' e.toLinearMap i k) • Q.σ k := by
    rw [hφ i]
    refine (twisting_pullback_point_smul_sum (L := L) p Finset.univ (κ c)
      (fun k ↦ κ (LinearMap.toMatrix' e.toLinearMap i k)) P.σ).trans ?_
    exact congrArg (fun t : Γ((L.pullback p.left).module, ⊤) ↦ κ c • t)
      (Finset.sum_congr rfl fun k _ ↦ congrArg
        (fun t : Γ((L.pullback p.left).module, ⊤) ↦
          κ (LinearMap.toMatrix' e.toLinearMap i k) • t) (hQσ k).symm)
  have hScale : (κ c • ∑ k, κ (LinearMap.toMatrix' e.toLinearMap i k) • Q.σ k) =
      κ (c * eig) • Q.σ i := by rw [hSum, smul_smul, ← map_mul]
  have hAction : (fixedLineAction L neg p.left hp φ).hom.app ⊤ (Q.σ i) =
      pull (φ.hom.app ⊤ (Scheme.Modules.pullbackLocalSection neg (P.σ i))) := by
    rw [hQσ i]
    exact fixedLineAction_app_pullbackSection L neg p.left hp φ (P.σ i)
  exact hAction.trans (hPull.trans hScale)

private theorem twisting_presentation_cast {Y : Scheme} {M : Y.Modules}
    {f g : Y ⟶ CSpec} {d : ℕ} (h : f = g) (P : M.ProjPresentation f d) :
    (h ▸ P : M.ProjPresentation g d).toProj = P.toProj ∧
      ∀ i, (h ▸ P : M.ProjPresentation g d).σ i = P.σ i := by
  subst g
  exact ⟨rfl, fun _ ↦ rfl⟩

theorem projective_fixedLineAction_eq_refl_iff_eigenvalues_eq_aux
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [IsProjective X.hom]
    {d : ℕ} (j : X.left ⟶ ProjC[d]) (neg : X.left ⟶ X.left)
    (e : CoordinateSpace d ≃ₗ[ℂ] CoordinateSpace d)
    (he : neg ≫ j = j ≫ (s2e_linearProjIso e).hom)
    (z x : ComplexPoint X) (hx : x.left ≫ neg = x.left)
    (v₀ v : CoordinateSpace d) (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    (h₀ : z.left ≫ j ≫ (ProjSpace.projectiveSpaceIso ℂ d).inv =
      (vectorToComplexPoint v₀ hv₀).left)
    (h₁ : x.left ≫ j ≫ (ProjSpace.projectiveSpaceIso ℂ d).inv =
      (vectorToComplexPoint v hv).left)
    (eigZero eigX : ℂ) (hEigZero : e v₀ = eigZero • v₀) (hEigX : e v = eigX • v)
    (N : NormalizedInversion
      ((lineOfInvertible (ProjSpace.isInvertible_twistingSheaf ℂ d)).pullback j) neg z.left) :
    fixedLineAction ((lineOfInvertible (ProjSpace.isInvertible_twistingSheaf ℂ d)).pullback j)
      neg x.left hx N.iso = Iso.refl _ ↔ eigX = eigZero := by
  let L := (lineOfInvertible (ProjSpace.isInvertible_twistingSheaf ℂ d)).pullback j
  let κ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
  let π := ProjSpace.π ℂ d
  let F := ProjSpace.projectiveSpaceIso ℂ d
  have hPoint (p : ComplexPoint X) (w : CoordinateSpace d) (hw : w ≠ 0)
      (hp : p.left ≫ j ≫ F.inv = (vectorToComplexPoint w hw).left) :
      p.left ≫ j = (vectorToComplexPoint w hw).left ≫ F.hom := by
    apply (cancel_mono F.inv).mp
    rw [Category.assoc, hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hΓ : Function.Bijective fun r : ℂ ↦ X.hom.appTop (κ r) := by
    let f := κ ≫ X.hom.appTop
    have hInt : f.hom.IsIntegral :=
      RingHom.isIntegral_respectsIso.2 X.hom.appTop.hom
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
        (isIntegral_appTop_of_universallyClosed X.hom)
    exact IsAlgClosed.ringHom_bijective_of_isIntegral f.hom hInt
  have hBase : j ≫ π = X.hom := by
    haveI : IsIso (κ ≫ X.hom.appTop) := (ConcreteCategory.isIso_iff_bijective _).mpr hΓ
    haveI : IsIso X.hom.appTop := IsIso.of_isIso_comp_left κ X.hom.appTop
    have hz : z.left ≫ j ≫ π = 𝟙 _ := by
      rw [← Category.assoc, hPoint z v₀ hv₀ h₀, Category.assoc,
        ProjSpace.projectiveSpaceIso_hom_π]
      exact (vectorToComplexPoint v₀ hv₀).w
    have hzBase : z.left ≫ X.hom = 𝟙 CSpec := z.w
    haveI : IsIso (X.hom.appTop ≫ z.left.appTop) := by
      rw [← Scheme.Hom.comp_appTop, hzBase, Scheme.Hom.id_appTop]
      infer_instance
    haveI : IsIso z.left.appTop := IsIso.of_isIso_comp_left X.hom.appTop z.left.appTop
    have hcomp : (j ≫ π).appTop ≫ z.left.appTop = X.hom.appTop ≫ z.left.appTop :=
      congrArg (fun f : CSpec ⟶ CSpec ↦ f.appTop) (hz.trans hzBase.symm)
    apply ext_to_Spec
    apply (cancel_mono z.left.appTop).mp
    change (κ ≫ (j ≫ π).appTop) ≫ z.left.appTop = (κ ≫ X.hom.appTop) ≫ z.left.appTop
    exact (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) hcomp).trans (Category.assoc _ _ _).symm)
  have hNeg : neg ≫ X.hom = X.hom := by
    rw [← hBase, ← Category.assoc, he, Category.assoc]
    change j ≫ ((s2e_linearProjIso e).hom ≫ π) = j ≫ π
    unfold π ProjSpace.π
    rw [← Category.assoc (s2e_linearProjIso e).hom, s2e_linearProjIso_toSpecZero]
  let T := ProjSpace.twistingSheafPresentation ℂ d
  obtain ⟨P', _, hProj⟩ := T.exists_projPresentation_pullback_sigma_eq_toProj_eq j
  have hProj' : P'.toProj = j := hProj.trans (Category.comp_id j)
  let P : L.module.ProjPresentation X.hom d := hBase ▸ P'
  have hP : P.toProj = j := (twisting_presentation_cast hBase P').1.trans hProj'
  have hU : IsUnit (LinearMap.toMatrix' e.toLinearMap) :=
    (LinearMap.GeneralLinearGroup.ofLinearEquiv e).isUnit.map LinearMap.toMatrixAlgEquiv'.toRingHom
  obtain ⟨Q, hQσ, hQ⟩ := P.exists_sigma_eq_sum_smul_toProj_eq_comp_linMap _ hU
  obtain ⟨R', hRσ', hR'⟩ := P.exists_projPresentation_pullback_sigma_eq_toProj_eq neg
  let R : ((Scheme.Modules.pullback neg).obj L.module).ProjPresentation X.hom d := hNeg ▸ R'
  have hR : R.toProj = neg ≫ P.toProj :=
    (twisting_presentation_cast hNeg R').1.trans hR'
  have hRσ (i : Fin (d + 1)) :
      R.σ i = Scheme.Modules.pullbackLocalSection neg (P.σ i) :=
    ((twisting_presentation_cast hNeg R').2 i).trans (hRσ' i)
  obtain ⟨S, hS, hSσ⟩ := R.exists_of_iso N.iso
  have hQS : Q.toProj = S.toProj := by
    rw [hQ, hS, hR, hP, he, linearProj_hom_eq_linMap e hU]
  obtain ⟨c, hc⟩ := Q.exists_unit_appTop_smul_eq_of_toProj_eq_of_bijective S hQS hΓ
  have hφ (i : Fin (d + 1)) :
      N.iso.hom.app ⊤ (Scheme.Modules.pullbackLocalSection neg (P.σ i)) =
        X.hom.appTop (κ (c : ℂ)) •
          ∑ k, X.hom.appTop (κ (LinearMap.toMatrix' e.toLinearMap i k)) • P.σ k := by
    have hσ : Q.σ i = ∑ k, X.hom.appTop (κ (LinearMap.toMatrix' e.toLinearMap i k)) • P.σ k := by
      refine (hQσ i).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      exact congrArg (fun r : Γ(X.left, ⊤) ↦ r • P.σ k)
        (ConcreteCategory.congr_hom (twisting_appLE_top X.hom le_top)
          (κ (LinearMap.toMatrix' e.toLinearMap i k)))
    calc
      _ = S.σ i :=
        (congrArg (fun s : Γ((Scheme.Modules.pullback neg).obj L.module, ⊤) ↦
          N.iso.hom.app ⊤ s) (hRσ i)).symm.trans (hSσ i).symm
      _ = X.hom.appTop (κ (c : ℂ)) • Q.σ i := hc i
      _ = _ := congrArg (fun s : Γ(L.module, ⊤) ↦ X.hom.appTop (κ (c : ℂ)) • s) hσ
  have hZero := twisting_eigenpoint_action P neg N.iso e c hφ z N.zero_fixed v₀ hv₀ eigZero
    hEigZero (by rw [hP]; exact hPoint z v₀ hv₀ h₀)
  have hX := twisting_eigenpoint_action P neg N.iso e c hφ x hx v hv eigX hEigX
    (by rw [hP]; exact hPoint x v hv h₁)
  rw [hX, ← hZero.mp N.normalized]
  exact mul_right_inj' (Units.ne_zero c)

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.SupplierProofs
