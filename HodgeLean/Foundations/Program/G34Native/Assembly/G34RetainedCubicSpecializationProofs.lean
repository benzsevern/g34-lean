module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSpecializationDefs

import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Library.Curves.Picard.Families.ClosedKernelIso
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.DivisorPullbackSquares
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective
import HodgeLean.Foundations.Program.SchoenSelectedGeometryProjectiveSubscheme

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "X(" b ")" => degreeProjectiveSpace (GraphCubeFrameData.n (graphCubeFrameAt b))
local notation "loc(" s ")" => IsScalarTower.toAlgHom ℂ _ (Localization.Away s)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))

namespace G34RetainedCubicSpecializationProofs

open HodgeLean.Foundations.Curves.Picard.Families (closed_kernel_iso)
open HodgeLean.Foundations.Curves.Picard.LineBundles (ideal_parameter_square productMap_isPullback)

private theorem evaluations_detect_away {R W : Type} [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (s : R)
    (hdetect : ∀ r, (∀ w, q w r = 0) → r = 0)
    (Q : {w : W // q w s ≠ 0} → Localization.Away s →ₐ[ℂ] ℂ)
    (hq : EvaluationsOver (loc(s)) (fun w ↦ q w.val) Q) :
    ∀ x, (∀ w, Q w x = 0) → x = 0 := by
  intro x hx
  obtain ⟨⟨r, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers s) x
  have hsr : s * r = 0 := hdetect _ fun w ↦ by
    rw [map_mul]
    by_cases hs : q w s = 0
    · rw [hs, zero_mul]
    · let v : {w : W // q w s ≠ 0} := ⟨w, hs⟩
      have hqv : Q v (algebraMap R (Localization.Away s) r) = q w r :=
        DFunLike.congr_fun (hq v) r
      rw [← hqv, ← ht, map_mul, hx v, zero_mul, mul_zero]
  have hn := congrArg (algebraMap R (Localization.Away s)) hsr
  rw [map_mul, map_zero] at hn
  have hz := (IsLocalization.Away.algebraMap_isUnit s).mul_left_cancel
    (hn.trans (mul_zero _).symm)
  rw [hz] at ht
  exact (IsLocalization.map_units (Localization.Away s) t).mul_right_cancel
    (ht.trans (zero_mul _).symm)

private theorem spec_eval_loc {R W : Type} [CommRing R] [Algebra ℂ R]
    {q : W → R →ₐ[ℂ] ℂ} {s : R}
    {Q : {w : W // q w s ≠ 0} → Localization.Away s →ₐ[ℂ] ℂ}
    (hq : EvaluationsOver (loc(s)) (fun w ↦ q w.val) Q) (w : {w : W // q w s ≠ 0}) :
    spec(Q w) ≫ spec(loc(s)) = spec(q w.val) := by
  rw [← Spec.map_comp]
  exact congrArg (fun a : R →ₐ[ℂ] ℂ ↦ Spec.map (CommRingCat.ofHom a.toRingHom)) (hq w)

theorem retainedCubic_exists_flatChart_aux
    {b : wtr_Domain 4} {d k : ℕ} (hd : 0 < d)
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀] [Algebra.FiniteType ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    (A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀) (i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k)
    (hcont : ∀ r, Continuous (fun w : W₀ ↦ q₀ w r))
    (hI : ∀ w, grassmannianLocusDegreeIdeal (coefficientSpecMap (q₀ w) ≫ i) = retainedCubicIdeal (b := b) w.val)
    (hpoly : ∀ w, HasGeometricHilbertPolynomial (X(b)) (coefficientSpec ℂ) (projectiveDegreeTwist (N(b)))
      retainedCubicPolynomial (grassmannianLocusDegreeIdeal (coefficientSpecMap (q₀ w) ≫ i))) :
    Nonempty (RetainedCubicFlatChart A₃ i) := by
  obtain ⟨s, hs, J, Q, hJ, hflat, hQ, hcomap⟩ :=
    exists_hilbertChartIdeal_flat hd retainedCubicPolynomial i q₀ w₀ A₃.detects hpoly
  let l := coefficientSpecMap (IsScalarTower.toAlgHom ℂ R₀ (Localization.Away s))
  let sq := productMap_isPullback (X(b)) l
  have hη (j : Fin 17) :
      (l.left ≫ A₃.η j) ≫ CategoryTheory.Limits.pullback.snd (X(b)).hom (coefficientSpec R₀).hom =
        (𝟙 _) ≫ l.left := by
    rw [Category.assoc, A₃.η_section]
    exact (Category.comp_id l.left).trans (Category.id_comp l.left).symm
  let η (j : Fin 17) := sq.lift (l.left ≫ A₃.η j) (𝟙 _) (hη j)
  have hp : IsProjective (X(b)).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ (N(b))
  have hp' : IsProjective (pullback.snd (X(b)).hom (coefficientSpec (Localization.Away s)).hom) :=
    HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  refine ⟨⟨s, hs, isOpen_ne_fun (hcont s) continuous_const, Q, hQ, ?_,
    evaluations_detect_away q₀ s A₃.detects Q hQ, J, hJ, hflat,
    HodgeLean.Foundations.Program.s0_projective_comp_closedImmersion J.subschemeι _,
    fun w ↦ (hcomap w).trans (hI w.val), η, ?_, ?_⟩⟩
  · intro w
    ext x
    exact (DFunLike.congr_fun (hQ w) (a₀ x)).trans (DFunLike.congr_fun (A₃.evaluationsOver w.val) x)
  · exact fun j ↦ sq.lift_snd _ _ _
  · exact fun j ↦ sq.lift_fst _ _ _

private theorem productMap_fst (X : Over (Spec ↧ℂ)) {T S : Over (Spec ↧ℂ)}
    (t : T ⟶ S) : productMap X t ≫ pullback.fst X.hom S.hom = pullback.fst X.hom T.hom := by
  change pullback.lift (pullback.fst X.hom T.hom ≫ 𝟙 X.left)
    (pullback.snd X.hom T.hom ≫ t.left) _ ≫ pullback.fst X.hom S.hom = _
  rw [pullback.lift_fst, Category.comp_id]

theorem retainedCubic_exists_markedEmbeddedFibres_aux
    {b : wtr_Domain 4} {d k n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀} {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i) (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (δ : ∀ w, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hlabel : ∀ w j, orderedMark (F w) j ≫ (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val =
      retainedCubicMarkImage (b := b) n w.val j)
    (hp : ∀ w j, A₃.p w j = retainedCubicMarkImage (b := b) n w.val j) :
    let f := A.J.subschemeι ≫ pullback.snd (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom
    ∃ e : ∀ w : {w : W₀ // q₀ w A.s ≠ 0}, (F w.val).A ≅ pullback f (spec(A.q' w)),
      (∀ w : {w : W₀ // q₀ w A.s ≠ 0}, (e w).hom ≫ pullback.snd f (spec(A.q' w)) = (F w.val).f) ∧
      (∀ w : {w : W₀ // q₀ w A.s ≠ 0}, (e w).hom ≫ pullback.fst f (spec(A.q' w)) ≫ A.J.subschemeι ≫
        pullback.fst (X(b)).hom (coefficientSpec (Localization.Away A.s)).hom =
        (δ w.val).hom.left ≫ retainedCubicImmersion (b := b) w.val.val) ∧
      ∀ (w : {w : W₀ // q₀ w A.s ≠ 0}) j, orderedMark (F w.val) j ≫ (e w).hom ≫ pullback.fst f (spec(A.q' w)) ≫
        A.J.subschemeι = spec(A.q' w) ≫ A.η j := by
  dsimp only
  let X := X(b)
  let S := coefficientSpec (Localization.Away A.s)
  let T := coefficientSpec ℂ
  let r := pullback.fst X.hom T.hom
  let p := pullback.snd X.hom T.hom
  let f := A.J.subschemeι ≫ pullback.snd X.hom S.hom
  have hT : T.hom = 𝟙 (Spec ↧ℂ) := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
    rw [show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id]
  have : IsIso T.hom := hT.symm ▸ (Iso.refl _).isIso_hom
  have : IsIso r := inferInstanceAs (IsIso (pullback.fst X.hom T.hom))
  have hfib (w : {w : W₀ // q₀ w A.s ≠ 0}) :
      ∃ e : (F w.val).A ≅ pullback f (spec(A.q' w)),
        e.hom ≫ pullback.snd f (spec(A.q' w)) = (F w.val).f ∧
        e.hom ≫ pullback.fst f (spec(A.q' w)) ≫ A.J.subschemeι ≫ pullback.fst X.hom S.hom =
          (δ w.val).hom.left ≫ retainedCubicImmersion (b := b) w.val.val := by
    let v := w.val.val
    let ι := retainedCubicImmersion v
    let j₀ := (δ w.val).hom.left ≫ ι
    let j := j₀ ≫ (asIso r).inv
    have hι : ι ≫ X.hom = (boundary_g34_universalFamily.univ v.val).X.hom := by
      change (((graphCubeFrameAt b).chart.2.2 v).choose ≫
        (ProjSpace.projectiveSpaceIso ℂ (N(b))).hom) ≫ ProjSpace.π ℂ (N(b)) = _
      rw [Category.assoc, ProjSpace.projectiveSpaceIso_hom_π]
      exact ((graphCubeFrameAt b).chart.2.2 v).choose_spec.2.1
    have : IsClosedImmersion ι := by
      change IsClosedImmersion (((graphCubeFrameAt b).chart.2.2 v).choose ≫
        (ProjSpace.projectiveSpaceIso ℂ (N(b))).hom)
      let := ((graphCubeFrameAt b).chart.2.2 v).choose_spec.1
      infer_instance
    have : IsIso (δ w.val).hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map (δ w.val).hom))
    have : IsClosedImmersion j₀ := inferInstanceAs (IsClosedImmersion ((δ w.val).hom.left ≫ ι))
    have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (j₀ ≫ (asIso r).inv))
    let t : T ⟶ S := coefficientSpecMap (A.q' w)
    let a := productMap X t
    let K := A.J.comap a
    have hk : j.ker = K := by
      have hK : K = retainedCubicIdeal (b := b) w.val.val := A.comap w
      exact (closed_kernel_iso j₀ (asIso r)).trans
        ((congrArg (fun I ↦ I.comap r) (Scheme.Hom.ker_comp_of_isIso _ ι)).trans hK.symm)
    let e := asIso j.toImage ≪≫ eqToIso (congrArg Scheme.IdealSheafData.subscheme hk)
    have transport {I K : (Product X T).IdealSheafData} (h : I = K) :
        (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ K.subschemeι = I.subschemeι := by
      cases h
      exact Category.id_comp _
    have hE : e.hom ≫ K.subschemeι = j := by
      simp only [e, Iso.trans_hom, Category.assoc, transport hk]
      exact j.toImage_imageι
    have sq : IsPullback ((A.J.comapIso a).hom ≫ pullback.snd a A.J.subschemeι)
        (K.subschemeι ≫ p) f (spec(A.q' w)) := ideal_parameter_square X t A.J
    have hjr : j ≫ r = j₀ := by
      change (j₀ ≫ (asIso r).inv) ≫ (asIso r).hom = j₀
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hjp : j ≫ p = (F w.val).f := by
      have hpr : p = r ≫ X.hom := by
        calc
          p = p ≫ T.hom :=
            ((congrArg (fun m ↦ p ≫ m) hT).trans (Category.comp_id p)).symm
          _ = r ≫ X.hom := pullback.condition.symm
      rw [hpr, ← Category.assoc, hjr]
      exact (Category.assoc _ _ _).trans ((congrArg ((δ w.val).hom.left ≫ ·) hι).trans (Over.w (δ w.val).hom))
    refine ⟨e ≪≫ sq.isoPullback, ?_, ?_⟩
    · rw [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_snd, ← Category.assoc, hE, hjp]
    · simp only [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_fst_assoc]
      have hK : (A.J.comapIso a).hom ≫ pullback.snd a A.J.subschemeι ≫ A.J.subschemeι =
          K.subschemeι ≫ a := by
        rw [← pullback.condition, ← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
      rw [← Category.assoc (pullback.snd a A.J.subschemeι), ← Category.assoc (A.J.comapIso a).hom,
        hK, Category.assoc K.subschemeι, show a ≫ pullback.fst X.hom S.hom = r from productMap_fst X t,
        ← Category.assoc e.hom, hE]
      exact hjr
  choose e he hEmb using hfib
  refine ⟨e, he, hEmb, fun w j ↦ ?_⟩
  let l : S ⟶ coefficientSpec R₀ :=
    coefficientSpecMap (IsScalarTower.toAlgHom ℂ R₀ (Localization.Away A.s))
  have hη : A.η j ≫ pullback.fst X.hom S.hom =
      l.left ≫ A₃.η j ≫ pullback.fst X.hom (coefficientSpec R₀).hom := by
    have h := congrArg (fun m ↦ m ≫ pullback.fst X.hom (coefficientSpec R₀).hom) (A.η_restricted j)
    change (A.η j ≫ productMap X l) ≫ pullback.fst X.hom (coefficientSpec R₀).hom = _ at h
    simp only [Category.assoc, productMap_fst] at h
    change A.η j ≫ pullback.fst X.hom (coefficientSpec (Localization.Away A.s)).hom =
      spec(IsScalarTower.toAlgHom ℂ R₀ (Localization.Away A.s)) ≫
        A₃.η j ≫ pullback.fst X.hom (coefficientSpec R₀).hom
    exact h
  apply pullback.hom_ext
  · have ht : spec(A.q' w) ≫ l.left = spec(q₀ w.val) := spec_eval_loc A.overLocalization w
    have hηat : spec(A.q' w) ≫ A.η j ≫ pullback.fst X.hom S.hom =
        retainedCubicMarkImage (b := b) n w.val.val j := by
      rw [hη, ← Category.assoc (spec(A.q' w)) l.left, ht]
      exact (A₃.η_at w.val j).trans (hp w.val j)
    simp only [Category.assoc]
    change orderedMark (F w.val) j ≫ (e w).hom ≫ pullback.fst f (spec(A.q' w)) ≫
        A.J.subschemeι ≫ pullback.fst X.hom S.hom =
      spec(A.q' w) ≫ A.η j ≫ pullback.fst X.hom S.hom
    rw [hEmb w, hηat]
    exact hlabel w.val j
  · have hm : orderedMark (F w.val) j ≫ (F w.val).f = 𝟙 _ :=
      Fin.cases ((F w.val).L.one (𝟙 _)).2 (fun i ↦ ((F w.val).P i).2) j
    have hpoint : (e w).hom ≫ pullback.fst f (spec(A.q' w)) ≫ f = (F w.val).f ≫ spec(A.q' w) := by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (fun m ↦ m ≫ spec(A.q' w)) (he w)
    simp only [Category.assoc]
    change orderedMark (F w.val) j ≫ (e w).hom ≫ pullback.fst f (spec(A.q' w)) ≫ f =
      spec(A.q' w) ≫ A.η j ≫ pullback.snd X.hom S.hom
    rw [hpoint, ← Category.assoc (orderedMark (F w.val) j), hm, Category.id_comp,
      A.η_section, Category.comp_id]

#print axioms retainedCubic_exists_flatChart_aux
#print axioms retainedCubic_exists_markedEmbeddedFibres_aux

end G34RetainedCubicSpecializationProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
