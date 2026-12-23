module

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartPolynomial
import HodgeLean.Foundations.Program.SchoenTowerL1bAffineIdeal

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveChartIdealComapProofs

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev groundChartRing (n : ℕ) (i : Fin (n + 1)) :=
  HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
    (MvPolynomial.X i)

private def groundCoordinates (n : ℕ) (i : Fin (n + 1)) :
    groundChartRing n i ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  (ProjSpace.chartPolynomialEquiv ℂ n i).trans
    (MvPolynomial.renameEquiv ℂ (finSuccAboveEquiv i).symm)

private abbrev groundAway (n : ℕ) (i : Fin (n + 1)) :=
  Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
    (MvPolynomial.X i) (ProjSpace.X_mem_one ℂ n i) one_pos

private abbrev groundChart (n : ℕ) (i : Fin (n + 1)) :
    AffineSpace (Fin n) (Spec ↧ℂ) ⟶ (degreeProjectiveSpace n).left :=
  (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).hom ≫
    Spec.map (groundCoordinates n i).toRingEquiv.toCommRingCatIso.hom ≫ groundAway n i

private theorem groundChart_over (n : ℕ) (i : Fin (n + 1)) :
    groundChart n i ≫ (degreeProjectiveSpace n).hom =
      AffineSpace (Fin n) (Spec ↧ℂ) ↘ Spec ↧ℂ := by
  change (_ ≫ _ ≫ groundAway n i) ≫ ProjSpace.π ℂ n = _
  rw [Category.assoc, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]
  have hc :
      CommRingCat.ofHom (algebraMap ℂ (groundChartRing n i)) ≫
        (groundCoordinates n i).toRingEquiv.toCommRingCatIso.hom =
        CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ) :=
    CommRingCat.hom_ext (RingHom.ext fun c => (groundCoordinates n i).commutes c)
  rw [hc]
  let e := AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)
  have hw : e.inv ≫ (AffineSpace (Fin n) (Spec ↧ℂ) ↘ Spec ↧ℂ) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)) :=
    AffineSpace.SpecIso_inv_over _
  exact (congrArg (e.hom ≫ ·) hw.symm).trans (e.hom_inv_id_assoc _)

private abbrev parameterProjection (n : ℕ) (S : Over (Spec ↧ℂ)) :
    AffineSpace (Fin n) S.left ⟶ S.left :=
  AffineSpace (Fin n) S.left ↘ S.left

private def parameterChart (n : ℕ) (S : Over (Spec ↧ℂ)) (i : Fin (n + 1)) :
    AffineSpace (Fin n) S.left ⟶ Product (degreeProjectiveSpace n) S :=
  pullback.lift (AffineSpace.map (Fin n) S.hom ≫ groundChart n i)
    (parameterProjection n S) (by
      rw [Category.assoc, groundChart_over, AffineSpace.map_over])

private theorem parameterChart_square (n : ℕ) (S : Over (Spec ↧ℂ)) (i : Fin (n + 1)) :
    IsPullback (AffineSpace.map (Fin n) S.hom) (parameterChart n S i)
      (groundChart n i) (pullback.fst (degreeProjectiveSpace n).hom S.hom) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback _ _)
  rw [show parameterChart n S i ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom =
    parameterProjection n S from pullback.lift_snd _ _ _, groundChart_over]
  exact AffineSpace.isPullback_map S.hom

private instance parameterChart_isOpenImmersion
    (n : ℕ) (S : Over (Spec ↧ℂ)) (i : Fin (n + 1)) :
    IsOpenImmersion (parameterChart n S i) :=
  MorphismProperty.of_isPullback (parameterChart_square n S i)
    (show IsOpenImmersion (groundChart n i) from inferInstance)

private theorem parameterChart_range (n : ℕ) (S : Over (Spec ↧ℂ)) (i : Fin (n + 1)) :
    (parameterChart n S i).opensRange =
      (pullback.fst (degreeProjectiveSpace n).hom S.hom) ⁻¹ᵁ ProjSpace.standardOpen ℂ n i := by
  let sq := parameterChart_square n S i
  let p := pullback.fst (degreeProjectiveSpace n).hom S.hom
  let j := pullback.snd (groundChart n i) p
  calc
    _ = (sq.isoPullback.hom ≫ j).opensRange := TopologicalSpace.Opens.ext
      (congrArg (fun f : AffineSpace (Fin n) S.left ⟶ Product (degreeProjectiveSpace n) S =>
        Set.range f) sq.isoPullback_hom_snd.symm)
    _ = p ⁻¹ᵁ (groundChart n i).opensRange := by
      rw [Scheme.Hom.opensRange_comp_of_isIso]
      exact Scheme.Hom.opensRange_pullbackSnd _ _
    _ = _ := by
      show p ⁻¹ᵁ (groundChart n i).opensRange = _
      rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso,
        Proj.opensRange_awayι]

private theorem parameterChart_naturality (n : ℕ) {S T : Over (Spec ↧ℂ)}
    (g : T ⟶ S) (i : Fin (n + 1)) :
    parameterChart n T i ≫ productMap (degreeProjectiveSpace n) g =
      AffineSpace.map (Fin n) g.left ≫ parameterChart n S i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, productMap, pullback.map, pullback.lift_fst, Category.comp_id,
      parameterChart, pullback.lift_fst, ← AffineSpace.map_comp_assoc, Over.w]
  · simp only [Category.assoc, productMap, pullback.map, pullback.lift_snd, parameterChart,
      pullback.lift_snd, pullback.lift_snd_assoc, parameterProjection, AffineSpace.map_over]

private theorem topSections_isIso {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j]
    (U : Y.Opens) (hU : U = j ''ᵁ ⊤) (h : ⊤ ≤ j ⁻¹ᵁ U) :
    IsIso (j.appLE U ⊤ h) := by
  subst U
  rw [← j.appIso_hom']
  infer_instance

private abbrev chartEval (n : ℕ) (S : Scheme.{0}) :
    CommRingCat.of (MvPolynomial (Fin n) (Γ(S, ⊤))) ⟶
      Γ(AffineSpace (Fin n) S, ⊤) :=
  CommRingCat.ofHom (MvPolynomial.eval₂Hom ((AffineSpace (Fin n) S ↘ S).appTop).hom
    (AffineSpace.coord S))

private instance chartEval_isIso (n : ℕ) (S : Scheme.{0}) [IsAffine S] :
    IsIso (chartEval n S) := by
  let e := AffineSpace.isoOfIsAffine (Fin n) S
  have h : e.hom.appTop = (Scheme.ΓSpecIso _).hom ≫ chartEval n S :=
    AffineSpace.isoOfIsAffine_hom_appTop S
  letI : IsIso e.hom.appTop := Scheme.Γ.map_isIso e.hom.op
  haveI : IsIso ((Scheme.ΓSpecIso _).hom ≫ chartEval n S) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso _).hom (chartEval n S)

private theorem chartEval_naturality (n : ℕ) {S T : Scheme.{0}} (g : T ⟶ S) :
    chartEval n S ≫ (AffineSpace.map (Fin n) g).appTop =
      CommRingCat.ofHom (MvPolynomial.map g.appTop.hom) ≫ chartEval n T := by
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    have h := congrArg (fun f : AffineSpace (Fin n) T ⟶ S => f.appTop.hom c)
      (AffineSpace.map_over (n := Fin n) g)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
    simpa only [chartEval, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C] using h
  · intro i
    simp only [chartEval, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X]
    exact AffineSpace.map_appTop_coord g i

private abbrev parameterOpen (n : ℕ) (S : Over (Spec ↧ℂ)) (aS : IsAffine S.left)
    (i : Fin (n + 1)) : (Product (degreeProjectiveSpace n) S).affineOpens :=
  letI := aS
  ⟨(parameterChart n S i).opensRange, isAffineOpen_opensRange _⟩

private abbrev parameterSections (n : ℕ) (S : Over (Spec ↧ℂ)) (i : Fin (n + 1)) :=
  (parameterChart n S i).appLE (parameterChart n S i).opensRange ⊤
    (Scheme.Hom.preimage_opensRange _).ge

private instance parameterSections_isIso (n : ℕ) (S : Over (Spec ↧ℂ)) (i : Fin (n + 1)) :
    IsIso (parameterSections n S i) :=
  topSections_isIso _ _ (Scheme.Hom.image_top_eq_opensRange _).symm _

private def coordinateIso (n : ℕ) (S : Over (Spec ↧ℂ)) (aS : IsAffine S.left)
    (i : Fin (n + 1)) :=
  letI := aS
  asIso (parameterSections n S i) ≪≫ (asIso (chartEval n S.left)).symm

private theorem parameterOpen_cover (n : ℕ) (S : Over (Spec ↧ℂ)) (aS : IsAffine S.left)
    (x : Product (degreeProjectiveSpace n) S) :
    ∃ i, x ∈ (parameterOpen n S aS i).1 := by
  let y := pullback.fst (degreeProjectiveSpace n).hom S.hom x
  have h : y ∈ ⨆ i, ProjSpace.twistingCover ℂ n i := by
    rw [ProjSpace.iSup_twistingCover]
    exact Set.mem_univ _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  refine ⟨i.down, ?_⟩
  change x ∈ (parameterChart n S i.down).opensRange
  rw [parameterChart_range]
  exact hi

private theorem parameterOpen_le (n : ℕ) {S T : Over (Spec ↧ℂ)} (g : T ⟶ S)
    (i : Fin (n + 1)) :
    (parameterChart n T i).opensRange ≤
      (productMap (degreeProjectiveSpace n) g) ⁻¹ᵁ (parameterChart n S i).opensRange := by
  rintro x ⟨y, rfl⟩
  refine ⟨AffineSpace.map (Fin n) g.left y, ?_⟩
  exact (congrArg (fun f : AffineSpace (Fin n) T.left ⟶
    Product (degreeProjectiveSpace n) S => f y) (parameterChart_naturality n g i)).symm

private theorem appLE_congr {X Y : Scheme} {f g : X ⟶ Y} (e : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private theorem parameterSections_naturality (n : ℕ) {S T : Over (Spec ↧ℂ)}
    (g : T ⟶ S) (i : Fin (n + 1)) :
    (productMap (degreeProjectiveSpace n) g).appLE (parameterChart n S i).opensRange
      (parameterChart n T i).opensRange (parameterOpen_le n g i) ≫ parameterSections n T i =
    parameterSections n S i ≫ (AffineSpace.map (Fin n) g.left).appTop := by
  let jS := parameterChart n S i
  let jT := parameterChart n T i
  let f := productMap (degreeProjectiveSpace n) g
  let a := AffineSpace.map (Fin n) g.left
  let hS := (Scheme.Hom.preimage_opensRange jS).ge
  let hT := (Scheme.Hom.preimage_opensRange jT).ge
  change f.appLE jS.opensRange jT.opensRange (parameterOpen_le n g i) ≫
    jT.appLE jT.opensRange ⊤ hT = jS.appLE jS.opensRange ⊤ hS ≫ a.appTop
  calc
    _ = (jT ≫ f).appLE jS.opensRange ⊤ _ :=
      Scheme.Hom.appLE_comp_appLE jT f _ _ _ _ hT
    _ = (a ≫ jS).appLE jS.opensRange ⊤ _ :=
      appLE_congr (parameterChart_naturality n g i) _ _ _ _
    _ = _ := by
      rw [← Scheme.Hom.appLE_comp_appLE a jS _ ⊤ ⊤ hS (Scheme.Hom.preimage_top a).ge]
      exact congrArg (jS.appLE jS.opensRange ⊤ hS ≫ ·)
        (show a.appLE ⊤ (a ⁻¹ᵁ ⊤) le_rfl = a.app ⊤ from a.appLE_eq_app)

private theorem coordinateIso_naturality (n : ℕ) {S T : Over (Spec ↧ℂ)}
    (aS : IsAffine S.left) (aT : IsAffine T.left) (g : T ⟶ S) (i : Fin (n + 1)) :
    (productMap (degreeProjectiveSpace n) g).appLE (parameterChart n S i).opensRange
      (parameterChart n T i).opensRange (parameterOpen_le n g i) ≫
        (coordinateIso n T aT i).hom =
    (coordinateIso n S aS i).hom ≫ CommRingCat.ofHom (MvPolynomial.map g.left.appTop.hom) := by
  letI := aS
  letI := aT
  let eS := asIso (chartEval n S.left)
  let eT := asIso (chartEval n T.left)
  let q := (productMap (degreeProjectiveSpace n) g).appLE (parameterChart n S i).opensRange
    (parameterChart n T i).opensRange (parameterOpen_le n g i)
  let p := CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) g.left.appTop.hom)
  let a := (AffineSpace.map (Fin n) g.left).appTop
  apply (cancel_mono eT.hom).mp
  change (q ≫ (parameterSections n T i ≫ eT.inv)) ≫ eT.hom =
    ((parameterSections n S i ≫ eS.inv) ≫ p) ≫ eT.hom
  have he : p ≫ eT.hom = eS.hom ≫ a := (chartEval_naturality n g.left).symm
  have hchart : q ≫ parameterSections n T i = parameterSections n S i ≫ a :=
    parameterSections_naturality n g i
  calc
    _ = q ≫ parameterSections n T i := by
      rw [Category.assoc, Category.assoc, eT.inv_hom_id, Category.comp_id]
    _ = parameterSections n S i ≫ a := hchart
    _ = _ := by
      rw [Category.assoc, Category.assoc, he, eS.inv_hom_id_assoc]

/-- The standard charts also identify the target chart's full inverse image.
Source: Stacks Project (2026), Lemma 27.13.3 (Tag 01NG) and §29.2,
Lemmas 29.2.1 and 29.2.4, checked against source. -/
theorem exists_projectiveProduct_chart_ideal_comap_preimage (n : ℕ) :
    let X := degreeProjectiveSpace n
    ∃ (U : ∀ (S : Over (Spec ↧ℂ)), IsAffine S.left →
          Fin (n + 1) → (Product X S).affineOpens)
      (e : ∀ (S : Over (Spec ↧ℂ)) (aS : IsAffine S.left) (i : Fin (n + 1)),
        Γ(Product X S, (U S aS i).1) ≃+* MvPolynomial (Fin n) (Γ(S.left, ⊤))),
      (∀ (S : Over (Spec ↧ℂ)) (aS : IsAffine S.left) (x : Product X S),
        ∃ i, x ∈ (U S aS i).1) ∧
      (∀ {S T : Over (Spec ↧ℂ)} (aS : IsAffine S.left) (aT : IsAffine T.left)
        (g : T ⟶ S) (i : Fin (n + 1)),
          (productMap X g) ⁻¹ᵁ (U S aS i).1 = (U T aT i).1) ∧
      (∀ {S T : Over (Spec ↧ℂ)} (aS : IsAffine S.left) (aT : IsAffine T.left)
        (g : T ⟶ S) (i : Fin (n + 1)),
        ∃ h : (U T aT i).1 ≤ (productMap X g) ⁻¹ᵁ (U S aS i).1,
          (e T aT i).toRingHom.comp
              ((productMap X g).appLE (U S aS i).1 (U T aT i).1 h).hom =
            (MvPolynomial.map g.left.appTop.hom).comp (e S aS i).toRingHom ∧
          ∀ I : (Product X S).IdealSheafData,
            ((I.comap (productMap X g)).ideal (U T aT i)).map
                (e T aT i).toRingHom =
              ((I.ideal (U S aS i)).map (e S aS i).toRingHom).map
                (MvPolynomial.map g.left.appTop.hom)) := by
  dsimp only
  refine ⟨parameterOpen n, fun S aS i => (coordinateIso n S aS i).commRingCatIsoToRingEquiv,
    parameterOpen_cover n, ?_, ?_⟩
  · intro S T aS aT g i
    change (productMap (degreeProjectiveSpace n) g) ⁻¹ᵁ
      (parameterChart n S i).opensRange = (parameterChart n T i).opensRange
    rw [parameterChart_range, parameterChart_range, ← Scheme.Hom.comp_preimage]
    have h : productMap (degreeProjectiveSpace n) g ≫
      pullback.fst (degreeProjectiveSpace n).hom S.hom =
      pullback.fst (degreeProjectiveSpace n).hom T.hom := by
      simp only [productMap, pullback.map, pullback.lift_fst, Category.comp_id]
    rw [h]
  · intro S T aS aT g i
    let h := parameterOpen_le n g i
    let f := productMap (degreeProjectiveSpace n) g
    let U := parameterOpen n S aS i
    let V := parameterOpen n T aT i
    let eS := (coordinateIso n S aS i).commRingCatIsoToRingEquiv.toRingHom
    let eT := (coordinateIso n T aT i).commRingCatIsoToRingEquiv.toRingHom
    let m := MvPolynomial.map (σ := Fin n) g.left.appTop.hom
    let b := (f.appLE U.1 V.1 h).hom
    have he : eT.comp b = m.comp eS :=
      congrArg CommRingCat.Hom.hom (coordinateIso_naturality n aS aT g i)
    refine ⟨h, he, ?_⟩
    intro I
    change ((I.comap f).ideal V).map eT = ((I.ideal U).map eS).map m
    rw [HodgeLean.Foundations.Program.s2v_l1b_comap_ideal_affine_charts f I U V h]
    change ((I.ideal U).map b).map eT = ((I.ideal U).map eS).map m
    exact (Ideal.map_map b eT).trans
      ((congrArg (fun k => (I.ideal U).map k) he).trans (Ideal.map_map eS m).symm)

theorem exists_projectiveProduct_chart_ideal_comap_aux (n : ℕ) :
    let X := degreeProjectiveSpace n
    ∃ (U : ∀ (S : Over (Spec ↧ℂ)), IsAffine S.left →
          Fin (n + 1) → (Product X S).affineOpens)
      (e : ∀ (S : Over (Spec ↧ℂ)) (aS : IsAffine S.left) (i : Fin (n + 1)),
        Γ(Product X S, (U S aS i).1) ≃+* MvPolynomial (Fin n) (Γ(S.left, ⊤))),
      (∀ (S : Over (Spec ↧ℂ)) (aS : IsAffine S.left) (x : Product X S),
        ∃ i, x ∈ (U S aS i).1) ∧
      (∀ {S T : Over (Spec ↧ℂ)} (aS : IsAffine S.left) (aT : IsAffine T.left)
        (g : T ⟶ S) (i : Fin (n + 1)),
        ∃ h : (U T aT i).1 ≤ (productMap X g) ⁻¹ᵁ (U S aS i).1,
          (e T aT i).toRingHom.comp
              ((productMap X g).appLE (U S aS i).1 (U T aT i).1 h).hom =
            (MvPolynomial.map g.left.appTop.hom).comp (e S aS i).toRingHom ∧
          ∀ I : (Product X S).IdealSheafData,
            ((I.comap (productMap X g)).ideal (U T aT i)).map
                (e T aT i).toRingHom =
              ((I.ideal (U S aS i)).map (e S aS i).toRingHom).map
                (MvPolynomial.map g.left.appTop.hom)) := by
  obtain ⟨U, e, cover, _, compat⟩ := exists_projectiveProduct_chart_ideal_comap_preimage n
  exact ⟨U, e, cover, compat⟩

#print axioms exists_projectiveProduct_chart_ideal_comap_preimage

#print axioms exists_projectiveProduct_chart_ideal_comap_aux

end ProjectiveChartIdealComapProofs

end HodgeLean.Foundations.Library.Hilbert
