module

public import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionDefs

/-! # Complex points in the finite charts of a line completion -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne

namespace HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

variable {X : Over (Spec ↧ℂ)} {L : Line X.left} [(splitModule L).IsQuasicoherent]

private abbrev chartConstants (U : X.left.affineOpens) :
    Γ(X.left, U) →+* finiteChartRing L U :=
  SymmetricAlgebra.toAway (SymmetricAlgebra.ι _ _ (unitGenerator L U))

@[reassoc]
private theorem finiteChartInclusion_projection (U : X.left.affineOpens) :
    finiteChartInclusion L U ≫ (projection X L).left =
      Spec.map (CommRingCat.ofHom (chartConstants (L := L) U)) ≫
        (affineOpens_isAffineOpen U).isoSpec.inv ≫ (U : X.left.Opens).ι := by
  have hglue : projInclusion L U ≫ (projection X L).left =
      affineProjectiveBundle.π Γ(X.left, U) Γ(splitModule L, U) ≫
        (affineOpens_isAffineOpen U).isoSpec.inv ≫ (U : X.left.Opens).ι :=
    ((projectiveBundleGluingData (splitModule L)).ι_toBase U).trans (Category.assoc _ _ _)
  unfold finiteChartInclusion
  rw [Category.assoc, hglue, affineProjectiveBundle.π]
  simp only [Category.assoc]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp_assoc]
  rfl

private def baseSpecPoint (U : X.left.affineOpens) (x : analyticOpen X U) :
    Spec ↧ℂ ⟶ Spec ↧Γ(X.left, U) :=
  (asOpenPoint X U x.val x.property).left ≫ (affineOpens_isAffineOpen U).isoSpec.hom

@[reassoc]
private theorem baseSpecPoint_proj (U : X.left.affineOpens) (x : analyticOpen X U) :
    baseSpecPoint U x ≫ (affineOpens_isAffineOpen U).isoSpec.inv ≫ (U : X.left.Opens).ι =
      x.val.left := by
  dsimp only [baseSpecPoint]
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact liftToOpen_fac X U x.val x.property

private theorem evaluate_eq_appLE {Y : Over (Spec ↧ℂ)} (z : ComplexPoint Y)
    {W : Y.left.Opens} (hz : z.left (IsLocalRing.closedPoint ℂ) ∈ W) (s : Γ(Y.left, W)) :
    Point.evaluate W s z =
      (Scheme.ΓSpecIso ↧ℂ).hom
        (z.left.appLE W ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem z.left hz).ge s) := by
  rw [Point.evaluate, dif_pos (show z.underlying ∈ W from hz)]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.germ_stalkClosedPointTo z.left W hz)) s

private theorem spec_preimage_eq {R : CommRingCat} (q : Spec ↧ℂ ⟶ Spec R) :
    (Scheme.ΓSpecIso R).inv ≫ q.appTop ≫ (Scheme.ΓSpecIso ↧ℂ).hom = Spec.preimage q := by
  have h := Scheme.ΓSpecIso_naturality (Spec.preimage q)
  rw [Spec.map_preimage] at h
  rw [h, Iso.inv_hom_id_assoc]

private theorem appLE_factor {T Y : Scheme} (q : Spec ↧ℂ ⟶ T) (j : T ⟶ Y)
    (z : Spec ↧ℂ ⟶ Y) (hq : q ≫ j = z) {W : Y.Opens}
    (hj : ⊤ ≤ j ⁻¹ᵁ W) (hz : ⊤ ≤ z ⁻¹ᵁ W) :
    j.appLE W ⊤ hj ≫ q.appTop = z.appLE W ⊤ hz := by
  subst z
  exact Scheme.Hom.appLE_comp_appLE q j W ⊤ ⊤ hj le_top

private theorem baseSpecPoint_evaluate (U : X.left.affineOpens) (x : analyticOpen X U)
    (r : Γ(X.left, U)) :
    (Spec.preimage (baseSpecPoint U x)).hom r = Point.evaluate U r x.val := by
  let g := liftToOpen X U x.val x.property
  let V : X.left.Opens := U
  have hg : g ≫ V.ι = x.val.left := liftToOpen_fac X U x.val x.property
  have hx : x.val.left (IsLocalRing.closedPoint ℂ) ∈ V := x.property
  have happ : V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv := by
    rw [V.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hcomp := appLE_factor g V.ι x.val.left hg V.ι_preimage_self.ge
    (Scheme.preimage_eq_top_of_closedPoint_mem x.val.left hx).ge
  rw [← spec_preimage_eq, evaluate_eq_appLE x.val hx,
    ← ConcreteCategory.congr_hom hcomp r, happ]
  change ((Scheme.ΓSpecIso Γ(X.left, U)).inv ≫
    (g ≫ (affineOpens_isAffineOpen U).isoSpec.hom).appTop ≫ (Scheme.ΓSpecIso ↧ℂ).hom) r =
      ((V.topIso.inv ≫ g.appTop ≫ (Scheme.ΓSpecIso ↧ℂ).hom) : _ ⟶ _) r
  rw [Scheme.Hom.comp_appTop, (affineOpens_isAffineOpen U).isoSpec_hom_appTop]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

set_option maxHeartbeats 400000 in
private theorem finiteChart_evaluate_of_lift (i : AffineFrame L)
    (z : ComplexPoint (completion X L))
    (q : Spec ↧ℂ ⟶ Spec ↧(finiteChartRing L i.base))
    (hq : q ≫ finiteChartInclusion L i.base = z.left)
    (s : Γ((splitModule L).projectiveBundle, finiteChartOpen L i.base)) :
    Point.evaluate (finiteChartOpen L i.base) s z =
      (Spec.preimage q).hom ((Scheme.ΓSpecIso ↧(finiteChartRing L i.base)).hom
        (((finiteChartInclusion L i.base).appIso ⊤).hom s)) := by
  let j := finiteChartInclusion L i.base
  let W := finiteChartOpen L i.base
  have hz : z.left (IsLocalRing.closedPoint ℂ) ∈ W := by
    change z.left (IsLocalRing.closedPoint ℂ) ∈ j ''ᵁ ⊤
    rw [← hq]
    exact ⟨q (IsLocalRing.closedPoint ℂ), trivial, rfl⟩
  have hchart : ⊤ ≤ j ⁻¹ᵁ W := (Scheme.Hom.preimage_image_eq j ⊤).ge
  have happ : j.appLE W ⊤ hchart = (j.appIso ⊤).hom := (j.appIso_hom' ⊤).symm
  have hcomp := appLE_factor q j z.left hq hchart
    (Scheme.preimage_eq_top_of_closedPoint_mem z.left hz).ge
  rw [happ] at hcomp
  have hpreimage := Scheme.ΓSpecIso_naturality (Spec.preimage q)
  rw [Spec.map_preimage] at hpreimage
  calc
    Point.evaluate W s z = (Scheme.ΓSpecIso ↧ℂ).hom
        (z.left.appLE W ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem z.left hz).ge s) :=
      evaluate_eq_appLE z hz s
    _ = (Scheme.ΓSpecIso ↧ℂ).hom (q.appTop ((j.appIso ⊤).hom s)) :=
      congrArg (fun v : Γ(Spec ↧ℂ, ⊤) ↦ (Scheme.ΓSpecIso ↧ℂ).hom v)
        (ConcreteCategory.congr_hom hcomp s).symm
    _ = _ := ConcreteCategory.congr_hom hpreimage ((j.appIso ⊤).hom s)

set_option maxHeartbeats 400000 in
private theorem fibreCoordinate_evaluate_of_lift (i : AffineFrame L)
    (z : ComplexPoint (completion X L))
    (q : Spec ↧ℂ ⟶ Spec ↧(finiteChartRing L i.base))
    (hq : q ≫ finiteChartInclusion L i.base = z.left) :
    Point.evaluate (finiteChartOpen L i.base) (fibreCoordinate i) z =
      (Spec.preimage q).hom (frameRatio i) := by
  let j := finiteChartInclusion L i.base
  have hpullback : (j.appIso ⊤).hom (fibreCoordinate i) =
      (Scheme.ΓSpecIso ↧(finiteChartRing L i.base)).inv (frameRatio i) :=
    ConcreteCategory.congr_hom (j.appIso ⊤).inv_hom_id _
  have hratio : (Scheme.ΓSpecIso ↧(finiteChartRing L i.base)).hom
      ((j.appIso ⊤).hom (fibreCoordinate i)) = frameRatio i :=
    (congrArg (fun v : Γ(Spec ↧(finiteChartRing L i.base), ⊤) ↦
      (Scheme.ΓSpecIso ↧(finiteChartRing L i.base)).hom v) hpullback).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso ↧(finiteChartRing L i.base)).inv_hom_id _)
  exact (finiteChart_evaluate_of_lift i z q hq (fibreCoordinate i)).trans
    (congrArg (Spec.preimage q).hom hratio)

private def chartPointEvaluation (i : AffineFrame L)
    (hi : Function.Bijective (chartPolynomialMap i))
    (x : analyticOpen X i.base) (b : ℂ) : finiteChartRing L i.base →+* ℂ :=
  (Polynomial.eval₂RingHom (Spec.preimage (baseSpecPoint i.base x)).hom b).comp
    (RingEquiv.ofBijective (chartPolynomialMap i) hi).symm.toRingHom

private theorem chartPointEvaluation_constants (i : AffineFrame L)
    (hi : Function.Bijective (chartPolynomialMap i))
    (x : analyticOpen X i.base) (b : ℂ) (r : Γ(X.left, i.base)) :
    chartPointEvaluation i hi x b (chartConstants i.base r) =
      (Spec.preimage (baseSpecPoint i.base x)).hom r := by
  have hr : chartPolynomialMap i (Polynomial.C r) = chartConstants i.base r :=
    Polynomial.eval₂_C _ _
  rw [← hr]
  change Polynomial.eval₂RingHom _ _
    ((RingEquiv.ofBijective (chartPolynomialMap i) hi).symm
      ((RingEquiv.ofBijective (chartPolynomialMap i) hi) (Polynomial.C r))) = _
  rw [RingEquiv.symm_apply_apply]
  exact Polynomial.eval₂_C _ _

private theorem chartPointEvaluation_ratio (i : AffineFrame L)
    (hi : Function.Bijective (chartPolynomialMap i)) (x : analyticOpen X i.base) (b : ℂ) :
    chartPointEvaluation i hi x b (frameRatio i) = b := by
  have hr : chartPolynomialMap i Polynomial.X = frameRatio i := Polynomial.eval₂_X _ _
  rw [← hr]
  change Polynomial.eval₂RingHom _ _
    ((RingEquiv.ofBijective (chartPolynomialMap i) hi).symm
      ((RingEquiv.ofBijective (chartPolynomialMap i) hi) Polynomial.X)) = _
  rw [RingEquiv.symm_apply_apply]
  exact Polynomial.eval₂_X _ _

private theorem chartPointEvaluation_projection (i : AffineFrame L)
    (hi : Function.Bijective (chartPolynomialMap i)) (x : analyticOpen X i.base) (b : ℂ) :
    (Spec.map (CommRingCat.ofHom (chartPointEvaluation i hi x b)) ≫
      finiteChartInclusion L i.base) ≫ (projection X L).left = x.val.left := by
  rw [Category.assoc, finiteChartInclusion_projection, ← Spec.map_comp_assoc]
  have hconst :
      CommRingCat.ofHom (chartConstants i.base) ≫ CommRingCat.ofHom (chartPointEvaluation i hi x b) =
        Spec.preimage (baseSpecPoint i.base x) :=
    CommRingCat.hom_ext (RingHom.ext (chartPointEvaluation_constants i hi x b))
  rw [hconst, Spec.map_preimage, baseSpecPoint_proj]

/-- The point with affine coordinate `b` over `x` in the finite chart of `i`.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7) and §27.13 (Tag 01ND). -/
noncomputable def finiteChartPoint (i : AffineFrame L)
    (hi : Function.Bijective (chartPolynomialMap i)) (x : analyticOpen X i.base) (b : ℂ) :
    ComplexPoint (completion X L) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (chartPointEvaluation i hi x b)) ≫
    finiteChartInclusion L i.base) <| by
      change (_ ≫ _) ≫ (projection X L).left ≫ X.hom = 𝟙 _
      rw [← Category.assoc, chartPointEvaluation_projection, Over.w]
      rfl

/-- The polynomial chart point has the given base point and fibre coordinate.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7) and §27.13 (Tag 01ND). -/
theorem finiteChartPoint_spec (i : AffineFrame L)
    (hi : Function.Bijective (chartPolynomialMap i)) (x : analyticOpen X i.base) (b : ℂ) :
    Point.map (projection X L) (finiteChartPoint i hi x b) = x.val ∧
    (finiteChartPoint i hi x b).underlying ∈ finiteChartOpen L i.base ∧
    Point.evaluate (finiteChartOpen L i.base) (fibreCoordinate i)
      (finiteChartPoint i hi x b) = b := by
  let q := Spec.map (CommRingCat.ofHom (chartPointEvaluation i hi x b))
  refine ⟨Over.OverMorphism.ext (chartPointEvaluation_projection i hi x b), ?_, ?_⟩
  · exact ⟨q (IsLocalRing.closedPoint ℂ), trivial, rfl⟩
  · rw [fibreCoordinate_evaluate_of_lift i _ q rfl]
    change (Spec.preimage (Spec.map (CommRingCat.ofHom (chartPointEvaluation i hi x b)))).hom
      (frameRatio i) = b
    rw [Spec.preimage_map]
    exact chartPointEvaluation_ratio i hi x b

/-- Within the same finite chart, the base point and affine coordinate determine the point.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7) and §27.13 (Tag 01ND). -/
theorem eq_finiteChartPoint (i : AffineFrame L)
    (hi : Function.Bijective (chartPolynomialMap i)) (x : analyticOpen X i.base) (b : ℂ)
    (z : ComplexPoint (completion X L))
    (hz : z.underlying ∈ finiteChartOpen L i.base)
    (hbase : Point.map (projection X L) z = x.val)
    (hcoord : Point.evaluate (finiteChartOpen L i.base) (fibreCoordinate i) z = b) :
    z = finiteChartPoint i hi x b := by
  let j := finiteChartInclusion L i.base
  let k := (affineOpens_isAffineOpen i.base).isoSpec.inv ≫ (i.base : X.left.Opens).ι
  have hrange : Set.range z.left ⊆ Set.range j := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨y, _, hy⟩ := hz
    have hp : p = IsLocalRing.closedPoint ℂ :=
      Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    exact ⟨y, hy.trans (congrArg z.left hp).symm⟩
  let q := IsOpenImmersion.lift j z.left hrange
  have hq : q ≫ j = z.left := IsOpenImmersion.lift_fac j z.left hrange
  have hqproj : q ≫ Spec.map (CommRingCat.ofHom (chartConstants i.base)) =
      baseSpecPoint i.base x := by
    refine (cancel_mono k).mp ?_
    change (q ≫ Spec.map (CommRingCat.ofHom (chartConstants i.base))) ≫ k =
      baseSpecPoint i.base x ≫ k
    rw [Category.assoc, ← finiteChartInclusion_projection, ← Category.assoc, hq,
      baseSpecPoint_proj]
    exact congrArg Over.Hom.left hbase
  have hqconst :
      CommRingCat.ofHom (chartConstants i.base) ≫ Spec.preimage q =
        Spec.preimage (baseSpecPoint i.base x) := by
    rw [← Spec.preimage_map (CommRingCat.ofHom (chartConstants i.base)),
      ← Spec.preimage_comp, hqproj]
  have hqratio : (Spec.preimage q).hom (frameRatio i) = b :=
    (fibreCoordinate_evaluate_of_lift i z q hq).symm.trans hcoord
  have heval : (Spec.preimage q).hom = chartPointEvaluation i hi x b := by
    have hpoly : (Spec.preimage q).hom.comp (chartPolynomialMap i) =
        (chartPointEvaluation i hi x b).comp (chartPolynomialMap i) := by
      apply Polynomial.ringHom_ext
      · intro r
        change (Spec.preimage q).hom (chartPolynomialMap i (Polynomial.C r)) =
          chartPointEvaluation i hi x b (chartPolynomialMap i (Polynomial.C r))
        have hr : chartPolynomialMap i (Polynomial.C r) = chartConstants i.base r :=
          Polynomial.eval₂_C _ _
        rw [hr, chartPointEvaluation_constants]
        exact ConcreteCategory.congr_hom hqconst r
      · change (Spec.preimage q).hom (chartPolynomialMap i Polynomial.X) =
          chartPointEvaluation i hi x b (chartPolynomialMap i Polynomial.X)
        have hr : chartPolynomialMap i Polynomial.X = frameRatio i := Polynomial.eval₂_X _ _
        rw [hr, hqratio, chartPointEvaluation_ratio]
    ext y
    obtain ⟨p, rfl⟩ := hi.2 y
    exact DFunLike.congr_fun hpoly p
  apply Over.OverMorphism.ext
  change z.left = Spec.map (CommRingCat.ofHom (chartPointEvaluation i hi x b)) ≫ j
  have hring : Spec.preimage q = CommRingCat.ofHom (chartPointEvaluation i hi x b) :=
    CommRingCat.hom_ext heval
  rw [← hring, Spec.map_preimage, hq]

section Analytic

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The actual analytic coefficient in a subordinate affine frame is holomorphic.
Source: Serre, GAGA (1956), §2, no. 9, extension of scalars. -/
theorem analyticCoefficient_isHolFun (i : AffineFrame L)
    (s : ((analytifyModules X).obj L.module).val.obj (op ⊤)) :
    (f4_analytification X).IsHolFun (analyticCoefficient i s) := by
  let U := L.frameCover.opens i.center
  let V := analyticOpen X i.base
  letI : (Over.post (X := U) (Opens.map (analyticToZariski X))).IsContinuous
      ((Opens.grothendieckTopology X.left).over U)
      ((Opens.grothendieckTopology (TopCat.of (ComplexPoint X))).over (analyticOpen X U)) :=
    StageTwo.AnalyticPullback.opensOverPostSiteContinuous (analyticToZariski X) U
  let e := StageTwo.AnalyticPullback.pullbackFrame (analyticToZariski X)
    (analytificationRingMap X) U (frameOver (L.trivial i.center).choose_spec.2.some)
  let c : (f4_analytification X).atlas.holSubring (V : Set (ComplexPoint X)) :=
    localSheafFrameCoordinate e V ((Opens.map (analyticToZariski X)).map (homOfLE i.subordinate)).le
      (((analytifyModules X).obj L.module).val.map (homOfLE (le_top : V ≤ ⊤)).op s)
  exact c.property

/-- Substituting an actual analytic section into any regular function of its finite chart
  gives a holomorphic function on the corresponding base open.
Source: Serre, GAGA (1956), §2, nos. 7 and 9. -/
theorem finiteChartPoint_reg_pullback_isHolFun (i : AffineFrame L)
    (hi : Function.Bijective (chartPolynomialMap i))
    (s : ((analytifyModules X).obj L.module).val.obj (op ⊤))
    (t : Γ((completion X L).left, finiteChartOpen L i.base)) :
    (f4_analytification X).IsHolFun (fun x : analyticOpen X i.base ↦
      Point.evaluate (finiteChartOpen L i.base) t (finiteChartPoint i hi x
        (analyticCoefficient i s x))) := by
  let p : Polynomial Γ(X.left, i.base) :=
    (RingEquiv.ofBijective (chartPolynomialMap i) hi).symm
      ((Scheme.ΓSpecIso ↧(finiteChartRing L i.base)).hom
        (((finiteChartInclusion L i.base).appIso ⊤).hom t))
  have hpoint (x : analyticOpen X i.base) :
      Point.evaluate (finiteChartOpen L i.base) t (finiteChartPoint i hi x
        (analyticCoefficient i s x)) =
      p.eval₂ (Spec.preimage (baseSpecPoint i.base x)).hom (analyticCoefficient i s x) := by
    let e := CommRingCat.ofHom (chartPointEvaluation i hi x (analyticCoefficient i s x))
    let z := finiteChartPoint i hi x (analyticCoefficient i s x)
    have he : Spec.preimage (Spec.map e) = e := Spec.preimage_map e
    exact (finiteChart_evaluate_of_lift i z (Spec.map e) rfl t).trans
      (ConcreteCategory.congr_hom he _)
  rw [funext hpoint]
  let O := (f4_analytification X).atlas.holSubring (analyticOpen X i.base : Set (ComplexPoint X))
  change (fun x : analyticOpen X i.base ↦
    p.eval₂ (Spec.preimage (baseSpecPoint i.base x)).hom (analyticCoefficient i s x)) ∈ O
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval₂_add, Pi.add_def] using O.add_mem hp hq
  | monomial n r =>
    have hr : (fun x : analyticOpen X i.base ↦
        (Spec.preimage (baseSpecPoint i.base x)).hom r) ∈ O := by
      have heval : (fun x : analyticOpen X i.base ↦
          (Spec.preimage (baseSpecPoint i.base x)).hom r) =
          fun x : analyticOpen X i.base ↦ Point.evaluate i.base r x.val :=
        funext fun x ↦ baseSpecPoint_evaluate i.base x r
      rw [heval]
      exact f4_isHolFun_evaluate X i.base r
    have hs : analyticCoefficient i s ∈ O := analyticCoefficient_isHolFun i s
    simpa only [Polynomial.eval₂_monomial, Pi.mul_def, Pi.pow_def] using O.mul_mem hr (O.pow_mem hs n)

end Analytic

end HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteChartPoint
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteChartPoint_spec
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.eq_finiteChartPoint
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.analyticCoefficient_isHolFun
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteChartPoint_reg_pullback_isHolFun
