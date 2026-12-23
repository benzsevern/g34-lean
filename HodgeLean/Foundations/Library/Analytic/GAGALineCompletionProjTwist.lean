module

public import HodgeLean.Ported.Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorFrameTrivialization
import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionProjScaling

/-! # Relative projective bundles under a locally trivial twist -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open Scheme.Modules

namespace HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

private theorem span_range_eq_top_of_surjective
    {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Submodule.span R (Set.range f) = ⊤ := by
  rw [Set.range_eq_univ.mpr hf, Submodule.span_univ]

private def frameLinearEquiv {X : Scheme} (F : X.Modules) {T : X.Modules}
    {V U : X.Opens} {s : Γ(T, ⊤)} (hs : IsFrameOn s V) (hU : U ≤ V) :
    Γ(F, U) ≃ₗ[Γ(X, U)] Γ(F ⊗ T, U) :=
  LinearEquiv.ofBijective ((tensorSectionHomOver F s le_top).val.app (op (Over.mk (𝟙 U)))).hom
    (hs.bijective_tensorSections F le_top hU)

private theorem frameLinearEquiv_apply {X : Scheme} (F : X.Modules) {T : X.Modules}
    {V U : X.Opens} {s : Γ(T, ⊤)} (hs : IsFrameOn s V) (hU : U ≤ V) (m : Γ(F, U)) :
    frameLinearEquiv F hs hU m = tensorSections m (T.presheaf.map (homOfLE le_top).op s) :=
  rfl

namespace GAGALineCompletionProjTwist

/-- Tensoring by the frame gives the comparison on the affine projective bundle. -/
def frameProjIso {X : Scheme} (F : X.Modules) {T : X.Modules}
    {V : X.Opens} {s : Γ(T, ⊤)} (hs : IsFrameOn s V) (U : X.affineOpens)
    (hU : (U : X.Opens) ≤ V) :
    affineProjectiveBundle Γ(X, U) Γ(F ⊗ T, U) ≅ affineProjectiveBundle Γ(X, U) Γ(F, U) := by
  let e := frameLinearEquiv F hs hU
  let f : Γ(F, U) →ₗ[Γ(X, U)] Γ(F ⊗ T, U) := e
  let g : Γ(F ⊗ T, U) →ₗ[Γ(X, U)] Γ(F, U) := e.symm
  let hf := span_range_eq_top_of_surjective e.surjective
  let hg := span_range_eq_top_of_surjective e.symm.surjective
  refine ⟨affineProjectiveBundle.mapHom (𝟙 Γ(X, U)) f hf,
    affineProjectiveBundle.mapHom (𝟙 Γ(X, U)) g hg, ?_, ?_⟩
  · rw [← affineProjectiveBundle.mapHom_eq_comp (χ := 𝟙 Γ(X, U)) (Category.id_comp _).symm
      g f (LinearMap.id) (fun x => (e.apply_symm_apply x).symm) hg hf
      (span_range_eq_top_of_surjective Function.surjective_id)]
    exact affineProjectiveBundle.mapHom_eq_id rfl _ (fun _ => rfl) _
  · rw [← affineProjectiveBundle.mapHom_eq_comp (χ := 𝟙 Γ(X, U)) (Category.id_comp _).symm
      f g (LinearMap.id) (fun x => (e.symm_apply_apply x).symm) hf hg
      (span_range_eq_top_of_surjective Function.surjective_id)]
    exact affineProjectiveBundle.mapHom_eq_id rfl _ (fun _ => rfl) _

end GAGALineCompletionProjTwist

private theorem frameProjIso_hom_naturality {X : Scheme} (F : X.Modules) {T : X.Modules}
    [F.IsQuasicoherent] [(F ⊗ T).IsQuasicoherent]
    {V : X.Opens} {s : Γ(T, ⊤)} (hs : IsFrameOn s V) {U W : X.affineOpens}
    (j : U ⟶ W) (hW : (W : X.Opens) ≤ V) :
    (projectiveBundleFunctor (F ⊗ T)).map j ≫
        (GAGALineCompletionProjTwist.frameProjIso F hs W hW).hom =
      (GAGALineCompletionProjTwist.frameProjIso F hs U
        ((show (U : X.Opens) ≤ W from j.le).trans hW)).hom ≫
        (projectiveBundleFunctor F).map j := by
  have hj : (U : X.Opens) ≤ W := j.le
  have hU : (U : X.Opens) ≤ V := hj.trans hW
  let φ := X.presheaf.map (homOfLE hj).op
  let f := F.restrictionMap hj
  let g := (F ⊗ T).restrictionMap hj
  let eU : Γ(F, U) →ₗ[Γ(X, U)] Γ(F ⊗ T, U) := frameLinearEquiv F hs hU
  let eW : Γ(F, W) →ₗ[Γ(X, W)] Γ(F ⊗ T, W) := frameLinearEquiv F hs hW
  let k : Γ(F, W) →ₛₗ[φ.hom] Γ(F ⊗ T, U) := eU.comp f
  have hk (m : Γ(F, W)) : k m = g (eW m) := by
    change frameLinearEquiv F hs hU (f m) = g (frameLinearEquiv F hs hW m)
    rw [frameLinearEquiv_apply, frameLinearEquiv_apply]
    change tensorSections (F.presheaf.map (homOfLE hj).op m)
        (T.presheaf.map (homOfLE le_top).op s) =
      (F ⊗ T).presheaf.map (homOfLE hj).op
        (tensorSections m (T.presheaf.map (homOfLE le_top).op s))
    rw [map_tensorSections]
    congr 1
    change T.presheaf.map _ s = (T.presheaf.map _ ≫ T.presheaf.map _) s
    rw [← Functor.map_comp]
    rfl
  have hf := Scheme.Modules.span_range_restrictionMap_eq_top F U.2 W.2 hj
  have hg := Scheme.Modules.span_range_restrictionMap_eq_top (F ⊗ T) U.2 W.2 hj
  have heU := span_range_eq_top_of_surjective (frameLinearEquiv F hs hU).surjective
  have heW := span_range_eq_top_of_surjective (frameLinearEquiv F hs hW).surjective
  have hspan : Submodule.span Γ(X, U) (Set.range k) = ⊤ := by
    have hmap : Submodule.map eU (Submodule.span Γ(X, U) (Set.range f)) =
        Submodule.span Γ(X, U) (Set.range k) := by
      change Submodule.map eU (Submodule.span Γ(X, U) (Set.range f)) =
        Submodule.span Γ(X, U) (Set.range ((eU : Γ(F, U) → Γ(F ⊗ T, U)) ∘ f))
      rw [Submodule.map_span, Set.range_comp]
    rw [← hmap, hf, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (frameLinearEquiv F hs hU).surjective
  change affineProjectiveBundle.mapHom φ g hg ≫
      affineProjectiveBundle.mapHom (𝟙 Γ(X, W)) eW heW =
    affineProjectiveBundle.mapHom (𝟙 Γ(X, U)) eU heU ≫ affineProjectiveBundle.mapHom φ f hf
  rw [← affineProjectiveBundle.mapHom_eq_comp (χ := φ) (Category.id_comp _).symm
    eW g k hk heW hg hspan, ← affineProjectiveBundle.mapHom_eq_comp (χ := φ)
    (Category.comp_id _).symm f eU k (fun _ => rfl) hf heU hspan]

private theorem frameProjIso_hom_eq {X : Scheme} (F : X.Modules) {T : X.Modules}
    {V W : X.Opens} {s t : Γ(T, ⊤)} (hs : IsFrameOn s V) (ht : IsFrameOn t W)
    (U : X.affineOpens) (hU : (U : X.Opens) ≤ V) (hU' : (U : X.Opens) ≤ W) :
    (GAGALineCompletionProjTwist.frameProjIso F hs U hU).hom =
      (GAGALineCompletionProjTwist.frameProjIso F ht U hU').hom := by
  let sU : Γ(T, U) := T.presheaf.map (homOfLE le_top).op s
  let tU : Γ(T, U) := T.presheaf.map (homOfLE le_top).op t
  obtain ⟨a, ha : a • tU = sU⟩ := (ht.bijective le_top hU').surjective sU
  obtain ⟨b, hb : b • sU = tU⟩ := (hs.bijective le_top hU).surjective tU
  have hab : a * b = 1 := (hs.bijective le_top hU).injective (by
    change (a * b) • sU = (1 : Γ(X, U)) • sU
    rw [mul_smul, hb, ha, one_smul])
  let c : Γ(X, U)ˣ := Units.mkOfMulEqOne a b hab
  let f : Γ(F, U) →ₗ[Γ(X, U)] Γ(F ⊗ T, U) := frameLinearEquiv F hs hU
  let g : Γ(F, U) →ₗ[Γ(X, U)] Γ(F ⊗ T, U) := frameLinearEquiv F ht hU'
  let q : Γ(F, U) →ₗ[Γ(X, U)] Γ(F, U) := a • LinearMap.id
  have hq (m : Γ(F, U)) : q m = (c : Γ(X, U)) • m := rfl
  have hqspan := span_range_eq_top_of_surjective (f := q)
    (fun m => ⟨(↑c⁻¹ : Γ(X, U)) • m, by rw [hq, smul_smul, Units.mul_inv, one_smul]⟩)
  have hf := span_range_eq_top_of_surjective (frameLinearEquiv F hs hU).surjective
  have hg := span_range_eq_top_of_surjective (frameLinearEquiv F ht hU').surjective
  have h (m : Γ(F, U)) : f m = g (q m) := by
    change frameLinearEquiv F hs hU m = frameLinearEquiv F ht hU' (q m)
    rw [frameLinearEquiv_apply, frameLinearEquiv_apply]
    change tensorSections m sU = tensorSections (a • m) tU
    rw [← ha, tensorSections_smul_left, tensorSections_smul_right]
  have hProj : affineProjectiveBundle.mapHom (𝟙 Γ(X, U)) q hqspan = 𝟙 _ :=
    GAGALineCompletionProjScaling.affineMap_eq_id_of_unit q c hq hqspan
  change affineProjectiveBundle.mapHom (𝟙 Γ(X, U)) f hf =
    affineProjectiveBundle.mapHom (𝟙 Γ(X, U)) g hg
  rw [affineProjectiveBundle.mapHom_eq_comp (χ := 𝟙 Γ(X, U)) (Category.id_comp _).symm
    q g f h hqspan hg hf, hProj, Category.comp_id]

private theorem frameProjIso_hom_π {X : Scheme} (F : X.Modules) {T : X.Modules}
    [F.IsQuasicoherent] [(F ⊗ T).IsQuasicoherent]
    {V : X.Opens} {s : Γ(T, ⊤)} (hs : IsFrameOn s V) (U : X.affineOpens)
    (hU : (U : X.Opens) ≤ V) :
    (GAGALineCompletionProjTwist.frameProjIso F hs U hU).hom ≫
        (projectiveBundleNatTrans F).app U =
      (projectiveBundleNatTrans (F ⊗ T)).app U := by
  let e := frameLinearEquiv F hs hU
  change affineProjectiveBundle.mapHom (𝟙 Γ(X, U)) e
      (span_range_eq_top_of_surjective e.surjective) ≫
      (affineProjectiveBundle.π Γ(X, U) Γ(F, U) ≫ (affineOpens_isAffineOpen U).isoSpec.inv) =
    affineProjectiveBundle.π Γ(X, U) Γ(F ⊗ T, U) ≫ (affineOpens_isAffineOpen U).isoSpec.inv
  rw [affineProjectiveBundle.mapHom_π_assoc, Spec.map_id]
  exact congrArg (fun m : Spec Γ(X, U) ⟶ (U : X.Opens) =>
    affineProjectiveBundle.π Γ(X, U) Γ(F ⊗ T, U) ≫ m)
    (Category.id_comp (affineOpens_isAffineOpen U).isoSpec.inv)

private abbrev SubordinateAffine {X : Scheme} {I : Type} (V : I → X.Opens) :=
  {U : X.affineOpens // ∃ i, (U : X.Opens) ≤ V i}

private abbrev subordinateCover {X : Scheme} {I : Type} (V : I → X.Opens)
    (hV : ⨆ i, V i = ⊤) (d : X.directedAffineCover.RelativeGluingData) :
    d.glued.OpenCover :=
  Scheme.Cover.mkOfCovers (SubordinateAffine V) (fun U => d.cover.X U.1)
    (fun U => d.cover.f U.1) (fun x => by
      have hx : d.toBase x ∈ ⨆ i, V i := by rw [hV]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hi (V i).2
      let W : X.affineOpens := ⟨U, hU⟩
      have hr : x ∈ Set.range (colimit.ι d.functor W) := by
        rw [← d.preimage_toBase_eq_range_ι W, Scheme.directedAffineCover_f]
        exact ⟨⟨d.toBase x, hxU⟩, rfl⟩
      obtain ⟨y, hy⟩ := hr
      exact ⟨⟨W, i, hUV⟩, y, hy⟩)
    (fun U => d.cover.map_prop U.1)

private instance {X : Scheme} {I : Type} {V : I → X.Opens} {hV : ⨆ i, V i = ⊤}
    {d : X.directedAffineCover.RelativeGluingData} :
    Preorder (subordinateCover V hV d).I₀ := inferInstanceAs (Preorder (SubordinateAffine V))

private def subordinateCoverLocallyDirected {X : Scheme} {I : Type} (V : I → X.Opens)
    (hV : ⨆ i, V i = ⊤) (d : X.directedAffineCover.RelativeGluingData) :
    (subordinateCover V hV d).LocallyDirected where
  trans {i j} h := d.cover.trans (homOfLE h.le : i.1 ⟶ j.1)
  trans_id i := d.cover.trans_id i.1
  trans_comp {i j k} f g := d.cover.trans_comp
    (homOfLE f.le : i.1 ⟶ j.1) (homOfLE g.le : j.1 ⟶ k.1)
  w {i j} h := d.cover.trans_map (homOfLE h.le : i.1 ⟶ j.1)
  directed {i j} x := by
    change (pullback (d.cover.f i.1) (d.cover.f j.1)).carrier at x
    obtain ⟨k, f, g, y, hy⟩ := d.cover.exists_lift_trans_eq x
    obtain ⟨a, ha⟩ := i.2
    let W : X.affineOpens := k
    let f' : W ⟶ i.1 := f
    let g' : W ⟶ j.1 := g
    have hk : (W : X.Opens) ≤ i.1 := f'.le
    exact ⟨⟨W, a, hk.trans ha⟩, homOfLE f'.le, homOfLE g'.le, y, hy⟩
  property_trans {i j} h := d.cover.property_trans (homOfLE h.le : i.1 ⟶ j.1)

set_option maxHeartbeats 400000 in
private def isoOfSubordinateChartIsos {X : Scheme} {I : Type} (V : I → X.Opens)
    (hV : ⨆ i, V i = ⊤) (d d' : X.directedAffineCover.RelativeGluingData)
    (e : ∀ U : SubordinateAffine V, d'.cover.X U.1 ≅ d.cover.X U.1)
    (hNat : ∀ {U W : SubordinateAffine V} (j : U ⟶ W),
      d'.functor.map (homOfLE j.le : U.1 ⟶ W.1) ≫ (e W).hom =
        (e U).hom ≫ d.functor.map (homOfLE j.le : U.1 ⟶ W.1))
    (hBase : ∀ U, (e U).hom ≫ d.natTrans.app U.1 = d'.natTrans.app U.1) :
    { E : Over.mk d'.toBase ≅ Over.mk d.toBase //
      ∀ U : SubordinateAffine V, d'.cover.f U.1 ≫ E.hom.left = (e U).hom ≫ d.cover.f U.1 } := by
  let A := subordinateCover V hV d
  let B := subordinateCover V hV d'
  letI : A.LocallyDirected := subordinateCoverLocallyDirected V hV d
  letI : B.LocallyDirected := subordinateCoverLocallyDirected V hV d'
  let w : B.functorOfLocallyDirected ≅ A.functorOfLocallyDirected :=
    NatIso.ofComponents e (fun j => hNat j)
  let hA := A.isColimitCoconeOfLocallyDirected
  let hB := B.isColimitCoconeOfLocallyDirected
  let E := hB.coconePointsIsoOfNatIso hA w
  have hE (U : SubordinateAffine V) : B.f U ≫ E.hom = (e U).hom ≫ A.f U :=
    IsColimit.comp_coconePointsIsoOfNatIso_hom hB hA w U
  refine ⟨Over.isoMk E ?_, hE⟩
  change E.hom ≫ d.toBase = d'.toBase
  apply B.hom_ext
  intro U
  exact (Category.assoc (B.f U) E.hom d.toBase).symm.trans <|
    (congrArg (fun m => m ≫ d.toBase) (hE U)).trans <|
      (Category.assoc (e U).hom (A.f U) d.toBase).trans <|
        (congrArg (fun m => (e U).hom ≫ m) (d.ι_toBase U.1)).trans <|
          (Category.assoc (e U).hom (d.natTrans.app U.1) (X.directedAffineCover.f U.1)).symm.trans <|
            (congrArg (fun m => m ≫ X.directedAffineCover.f U.1) (hBase U)).trans
              (d'.ι_toBase U.1).symm

namespace GAGALineCompletionProjTwist

private def projectiveBundleIsoWithCharts {X : Scheme} (F : X.Modules) (T : X.Modules)
    [F.IsQuasicoherent] [(F ⊗ T).IsQuasicoherent] {I : Type} (V : I → X.Opens)
    (hV : ⨆ i, V i = ⊤) (s : I → Γ(T, ⊤)) (hs : ∀ i, IsFrameOn (s i) (V i)) :
    { E : Over.mk (F ⊗ T).projectiveBundleπ ≅ Over.mk F.projectiveBundleπ //
      ∀ (i : I) (U : X.affineOpens) (hU : (U : X.Opens) ≤ V i),
        (projectiveBundleGluingData (F ⊗ T)).cover.f U ≫ E.hom.left =
          (frameProjIso F (hs i) U hU).hom ≫ (projectiveBundleGluingData F).cover.f U } := by
  classical
  let d := projectiveBundleGluingData F
  let d' := projectiveBundleGluingData (F ⊗ T)
  let e (U : SubordinateAffine V) : d'.cover.X U.1 ≅ d.cover.X U.1 :=
    frameProjIso F (hs U.2.choose) U.1 U.2.choose_spec
  have hNat {U W : SubordinateAffine V} (j : U ⟶ W) :
      d'.functor.map (homOfLE j.le : U.1 ⟶ W.1) ≫ (e W).hom =
        (e U).hom ≫ d.functor.map (homOfLE j.le : U.1 ⟶ W.1) := by
    let k : U.1 ⟶ W.1 := homOfLE j.le
    have hUW : (U.1 : X.Opens) ≤ W.1 := k.le
    exact (frameProjIso_hom_naturality F (hs W.2.choose) k W.2.choose_spec).trans <|
      congrArg (fun m => m ≫ (projectiveBundleFunctor F).map k)
        (frameProjIso_hom_eq F (hs W.2.choose) (hs U.2.choose) U.1
          (hUW.trans W.2.choose_spec) U.2.choose_spec)
  let E := isoOfSubordinateChartIsos V hV d d' e hNat
    (fun U => frameProjIso_hom_π F (hs U.2.choose) U.1 U.2.choose_spec)
  refine ⟨E.val, ?_⟩
  intro i U hU
  let W : SubordinateAffine V := ⟨U, i, hU⟩
  exact (E.property W).trans <|
    congrArg (fun m => m ≫ d.cover.f U)
      (frameProjIso_hom_eq F (hs W.2.choose) (hs i) U W.2.choose_spec hU)

private theorem projectiveBundleIsoWithCharts_spec {X : Scheme} (F : X.Modules) (T : X.Modules)
    [F.IsQuasicoherent] [(F ⊗ T).IsQuasicoherent] {I : Type} (V : I → X.Opens)
    (hV : ⨆ i, V i = ⊤) (s : I → Γ(T, ⊤)) (hs : ∀ i, IsFrameOn (s i) (V i))
    (i : I) (U : X.affineOpens) (hU : (U : X.Opens) ≤ V i) :
    (projectiveBundleGluingData (F ⊗ T)).cover.f U ≫
        (projectiveBundleIsoWithCharts F T V hV s hs).val.hom.left =
      (frameProjIso F (hs i) U hU).hom ≫ (projectiveBundleGluingData F).cover.f U :=
  (projectiveBundleIsoWithCharts F T V hV s hs).property i U hU

/-- Local frames identify the projective bundle of a twist with the original one over the base.
Source: Stacks Project (2026), §27.21 (Tag 01OA), using the quotient convention for projective bundles. -/
def projectiveBundleIsoOfFrames {X : Scheme} (F : X.Modules) (T : X.Modules)
    [F.IsQuasicoherent] [(F ⊗ T).IsQuasicoherent] {I : Type} (V : I → X.Opens)
    (hV : ⨆ i, V i = ⊤) (s : I → Γ(T, ⊤)) (hs : ∀ i, IsFrameOn (s i) (V i)) :
    Over.mk (F ⊗ T).projectiveBundleπ ≅ Over.mk F.projectiveBundleπ := by
  exact (projectiveBundleIsoWithCharts F T V hV s hs).val

/-- On each affine open subordinate to a frame, the global twist comparison restricts to the
comparison induced by that frame.
Source: Stacks Project (2026), §27.21 (Tag 01OA), using the quotient convention for projective bundles. -/
theorem projectiveBundleIsoOfFrames_ι_hom {X : Scheme} (F : X.Modules) (T : X.Modules)
    [F.IsQuasicoherent] [(F ⊗ T).IsQuasicoherent] {I : Type} (V : I → X.Opens)
    (hV : ⨆ i, V i = ⊤) (s : I → Γ(T, ⊤)) (hs : ∀ i, IsFrameOn (s i) (V i))
    (i : I) (U : X.affineOpens) (hU : (U : X.Opens) ≤ V i) :
    (projectiveBundleGluingData (F ⊗ T)).cover.f U ≫
        (projectiveBundleIsoOfFrames F T V hV s hs).hom.left =
      (frameProjIso F (hs i) U hU).hom ≫ (projectiveBundleGluingData F).cover.f U :=
  projectiveBundleIsoWithCharts_spec F T V hV s hs i U hU

#print axioms frameProjIso
#print axioms projectiveBundleIsoOfFrames
#print axioms projectiveBundleIsoOfFrames_ι_hom

end GAGALineCompletionProjTwist

end HodgeLean.Foundations.Library.Analytic.GAGALineCompletion
