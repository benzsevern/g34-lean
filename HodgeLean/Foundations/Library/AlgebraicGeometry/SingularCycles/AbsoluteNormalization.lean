module

public import HodgeLean.Adapters.CycleClassSmoothCharts
public import HodgeLean.Adapters.NormalConeB4aClassHolomorphicCharts

@[expose] public section

/-! # Component representatives in normal charts

These arguments transport the existing component coclass section to an ambient chart.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.ComplexPoint
open TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open Filter Topology
namespace AlgebraicGeometry.SingularCycles

lemma absolute_chartNormalProjectionCoclass_pullback
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℕ)
    (e : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
    (d : OpenPartialHomeomorph N (F × (Fin c → ℂ)))
    (S : Set M) (T : Set N)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hT : ∀ y ∈ d.source, y ∈ T ↔ (d y).2 = 0)
    (V : Set M) (W : Set N) (hV : V ⊆ e.source) (hW : W ⊆ d.source)
    (φ : neighborhoodSupportComplementPair V S ⟶ neighborhoodSupportComplementPair W T)
    (hφ : ∀ y : V, (d (TopPair.Hom.fst φ y).1).2 = (e y.1).2) :
    relativeCohomologyMap ℚ (2 * c) φ
      (chartNormalProjectionCoclass F c d T hT W hW) =
        chartNormalProjectionCoclass E c e S hS V hV := by
  have hcomp : φ ≫ chartNormalProjectionPair F c d T hT W hW =
      chartNormalProjectionPair E c e S hS V hV := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      apply Subtype.ext
      change (d (TopPair.Hom.snd φ y).1.1).2 = (e y.1.1).2
      have hw : (TopPair.Hom.snd φ y).1 = TopPair.Hom.fst φ y.1 :=
        TopPair.Hom.w_apply φ y
      rw [hw]
      exact hφ y.1
    · ext y
      exact hφ y
  unfold chartNormalProjectionCoclass
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp]


set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
lemma absolute_supportOpenIso_toSheaf
    {X Y : TopCat.{0}} (f : Y ⟶ X) (hf : IsOpenEmbedding f)
    (S : Set X) (B : Set Y) (hB : f ⁻¹' S = B) (n : ℕ) :
    supportRelativeCohomologyToSheaf Y B n ≫
      (supportRelativeCohomologySheafOpenIso f hf S B hB n).hom.hom =
    (supportRelativeCohomologyPresheafOpenIso f hf S B hB n).inv ≫
      Functor.whiskerLeft hf.functor.op (supportRelativeCohomologyToSheaf X S n) := by
  let := hf.functor_isContinuous
  let := hf.functor_isCocontinuous
  change toSheafify (Opens.grothendieckTopology Y) _ ≫
    ((presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).map
      (supportRelativeCohomologyPresheafOpenIso f hf S B hB n).inv).hom ≫
    (supportOpenEmbeddingSheafificationIso f hf _).hom.hom = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc]
  congr 1
  exact hf.functor.toSheafify_pullbackSheafificationCompatibility
    AddCommGrpCat (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
    (supportRelativeCohomologyPresheaf X S n)

set_option backward.isDefEq.respectTransparency false in
lemma absolute_smoothClosedSupportCoclass_restrict_chart
    (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (m d : ℕ)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsClosedImmersion i.left] (z : ComplexPoint Y) :
    (smoothClosedSupportCoclassSheaf X Y i m d).presheaf.map
      (homOfLE (show smoothClosedSupportChartOpen X Y i m d z ≤ ⊤ from le_top)).op
      (smoothClosedSupportCoclassSection X Y i m d) =
    smoothClosedSupportChartSheafSection X Y i m d z := by
  apply TopCat.Presheaf.section_ext
  intro a ha
  rw [TopCat.Presheaf.germ_res_apply]
  exact (smoothClosedSupportCoclassSection_germ X Y i m d a).trans
    (smoothClosedSupportCoclassStalk_eq_chartGerm X Y i m d z a ha)

set_option backward.isDefEq.respectTransparency false in
lemma absolute_smoothClosedSupportCoclass_openImage_chart
    (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (m d : ℕ)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsClosedImmersion i.left] (z : ComplexPoint Y)
    {M : TopCat.{0}} (f : TopCat.of (ComplexPoint X) ⟶ M)
    (hf : IsOpenEmbedding f) (S : Set M)
    (hS : f ⁻¹' S = Set.range (Point.map i)) :
    (supportRelativeCohomologySheaf M S (2 * (d - m))).presheaf.map
      (hf.functor.map (homOfLE
        (show smoothClosedSupportChartOpen X Y i m d z ≤ ⊤ from le_top))).op
      (supportRelativeCohomologySectionOpenImage f hf S (Set.range (Point.map i)) hS
        (2 * (d - m)) (smoothClosedSupportCoclassSection X Y i m d)) =
    (supportRelativeCohomologyToSheaf M S (2 * (d - m))).app
      (Opposite.op (hf.functor.obj (smoothClosedSupportChartOpen X Y i m d z)))
      ((supportRelativeCohomologyPresheafOpenIso f hf S (Set.range (Point.map i)) hS
        (2 * (d - m))).inv.app (Opposite.op (smoothClosedSupportChartOpen X Y i m d z))
        (smoothClosedSupportChartCoclass X Y i m d z
          (smoothClosedSupportChartOpen X Y i m d z) (le_refl _))) := by
  have hn := ConcreteCategory.congr_hom
    ((supportRelativeCohomologySheafOpenIso f hf S (Set.range (Point.map i)) hS
      (2 * (d - m))).hom.hom.naturality
      (homOfLE (show smoothClosedSupportChartOpen X Y i m d z ≤ ⊤ from le_top)).op)
    (smoothClosedSupportCoclassSection X Y i m d)
  have hu := ConcreteCategory.congr_hom
    (NatTrans.congr_app (absolute_supportOpenIso_toSheaf f hf S
      (Set.range (Point.map i)) hS (2 * (d - m)))
      (Opposite.op (smoothClosedSupportChartOpen X Y i m d z)))
    (smoothClosedSupportChartCoclass X Y i m d z
      (smoothClosedSupportChartOpen X Y i m d z) (le_refl _))
  change _ = _ at hn
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    absolute_smoothClosedSupportCoclass_restrict_chart] at hn
  exact hn.symm.trans hu


set_option backward.isDefEq.respectTransparency false in
lemma absolute_smoothClosedSupportCoclass_transported_germ
    (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (m d : ℕ)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsClosedImmersion i.left] (z : ComplexPoint Y)
    {M : TopCat.{0}} (f : TopCat.of (ComplexPoint X) ⟶ M)
    (hf : IsOpenEmbedding f) (S : Set M)
    (hS : f ⁻¹' S = Set.range (Point.map i))
    (U : Opens M) (hU : hf.functor.obj ⊤ = U) :
    (supportRelativeCohomologySheaf M S (2 * (d - m))).presheaf.germ U
      (f (Point.map i z)) (hU ▸ ⟨Point.map i z, Set.mem_univ _, rfl⟩)
      (supportRelativeCohomologySectionOnOpen f hf S (Set.range (Point.map i)) hS
        (2 * (d - m)) U hU (smoothClosedSupportCoclassSection X Y i m d)) =
    supportRelativeCohomologyGerm M S (2 * (d - m))
      (hf.functor.obj (smoothClosedSupportChartOpen X Y i m d z)) (f (Point.map i z))
      ⟨Point.map i z, mem_smoothClosedSupportChartOpen X Y i m d z, rfl⟩
      ((supportRelativeCohomologyPresheafOpenIso f hf S (Set.range (Point.map i)) hS
        (2 * (d - m))).inv.app (Opposite.op (smoothClosedSupportChartOpen X Y i m d z))
        (smoothClosedSupportChartCoclass X Y i m d z
          (smoothClosedSupportChartOpen X Y i m d z) (le_refl _))) := by
  subst U
  change (supportRelativeCohomologySheaf M S (2 * (d - m))).presheaf.germ _ _ _
    ((supportRelativeCohomologySheaf M S (2 * (d - m))).presheaf.map (𝟙 _)
      (supportRelativeCohomologySectionOpenImage f hf S (Set.range (Point.map i)) hS
        (2 * (d - m)) (smoothClosedSupportCoclassSection X Y i m d))) = _
  rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  have h := (supportRelativeCohomologySheaf M S (2 * (d - m))).presheaf.germ_res_apply
    (hf.functor.map (homOfLE
      (show smoothClosedSupportChartOpen X Y i m d z ≤ ⊤ from le_top)))
    (f (Point.map i z))
    ⟨Point.map i z, mem_smoothClosedSupportChartOpen X Y i m d z, rfl⟩
    (supportRelativeCohomologySectionOpenImage f hf S (Set.range (Point.map i)) hS
      (2 * (d - m)) (smoothClosedSupportCoclassSection X Y i m d))
  rw [absolute_smoothClosedSupportCoclass_openImage_chart] at h
  exact h.symm


set_option backward.isDefEq.respectTransparency false in
lemma absolute_chartNormalProjectionCoclass_openImage
    {M N E : Type} [TopologicalSpace M] [TopologicalSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ)
    (f : M → N) (hf : IsOpenEmbedding f)
    (e : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
    (B : Set M) (S : Set N) (hB : f ⁻¹' S = B)
    (he : ∀ y ∈ e.source, y ∈ B ↔ (e y).2 = 0)
    (he' : ∀ y ∈ (e.lift_openEmbedding hf).source,
      y ∈ S ↔ (e.lift_openEmbedding hf y).2 = 0)
    (W : Set M) (hW : W ⊆ e.source) :
    (neighborhoodSupportPairImageCohomologyEquiv f hf.isEmbedding W B S
      (fun y _ => by rw [← hB]; rfl) (2 * c)).symm
      (chartNormalProjectionCoclass E c e B he W hW) =
    chartNormalProjectionCoclass E c (e.lift_openEmbedding hf) S he'
      (f '' W) (Set.image_mono hW) := by
  apply (neighborhoodSupportPairImageCohomologyEquiv f hf.isEmbedding W B S
    (fun y _ => by rw [← hB]; rfl) (2 * c)).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = relativeCohomologyMap ℚ (2 * c)
    (neighborhoodSupportPairImageIso f hf.isEmbedding W B S
      (fun y _ => by rw [← hB]; rfl)).hom _
  symm
  apply absolute_chartNormalProjectionCoclass_pullback
  intro y
  change (e.lift_openEmbedding hf (f y.1)).2 = (e y.1).2
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]


set_option backward.isDefEq.respectTransparency false in
lemma absolute_smoothClosedSupportCoclass_ambient_chart
    (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (m d : ℕ)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsClosedImmersion i.left] (z : ComplexPoint Y)
    {M : TopCat.{0}} (f : TopCat.of (ComplexPoint X) ⟶ M)
    (hf : IsOpenEmbedding f) (S : Set M)
    (hS : f ⁻¹' S = Set.range (Point.map i))
    (U : Opens M) (hU : hf.functor.obj ⊤ = U) :
    ∃ (e : OpenPartialHomeomorph M ((Fin m → ℂ) × (Fin (d - m) → ℂ))),
      e = (closedImmersionHolomorphicFlatteningChart X Y i m d z).lift_openEmbedding hf ∧
      ∃ (he : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
      (ha : f (Point.map i z) ∈ e.source),
      (supportRelativeCohomologySheaf M S (2 * (d - m))).presheaf.germ U
        (f (Point.map i z)) (hU ▸ ⟨Point.map i z, Set.mem_univ _, rfl⟩)
        (supportRelativeCohomologySectionOnOpen f hf S (Set.range (Point.map i)) hS
          (2 * (d - m)) U hU (smoothClosedSupportCoclassSection X Y i m d)) =
      supportRelativeCohomologyGerm M S (2 * (d - m)) ⟨e.source, e.open_source⟩
        (f (Point.map i z)) ha
        (chartNormalProjectionCoclass (Fin m → ℂ) (d - m) e S he e.source (le_refl _)) := by
  let e₀ := closedImmersionHolomorphicFlatteningChart X Y i m d z
  let e := e₀.lift_openEmbedding hf
  have he : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    change f y ∈ S ↔ (e₀.lift_openEmbedding hf (f y)).2 = 0
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    change y ∈ f ⁻¹' S ↔ _
    rw [hS]
    exact closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z y hy
  refine ⟨e, rfl, he, ⟨Point.map i z, mem_smoothClosedSupportChartOpen X Y i m d z, rfl⟩, ?_⟩
  have h := absolute_smoothClosedSupportCoclass_transported_germ X Y i m d z f hf S hS U hU
  convert h using 1
  congr 1
  exact (absolute_chartNormalProjectionCoclass_openImage (d - m) f hf e₀
    (Set.range (Point.map i)) S hS
    (closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z) he
    e₀.source (le_refl _)).symm
lemma absolute_component_smoothLift_point
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x : X.left) (a : ComplexPoint X)
    (ha : a ∈ cycleComponentSmoothSupportAmbientOpen X x)
    (haS : a ∈ cycleComponentSupport X x) :
    ∃ z : ComplexPoint (cycleComponentSmoothLocusOver X x),
      cycleComponentSmoothClosedLiftAmbientMap X x
        (Point.map (cycleComponentSmoothLocusClosedLiftOver X x) z) = a := by
  have hrange : a ∈ Set.range (cycleComponentSmoothClosedLiftAmbientMap X x) := by
    rw [← Set.image_univ]
    change a ∈ (cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x).functor.obj ⊤
    rw [cycleComponentSmoothClosedLiftAmbientMap_imageOpen]
    exact ha
  obtain ⟨b, rfl⟩ := hrange
  have hb : b ∈ Set.range (Point.map (cycleComponentSmoothLocusClosedLiftOver X x)) := by
    rw [← cycleComponentSmoothClosedLiftAmbientMap_support]
    exact haS
  obtain ⟨z, rfl⟩ := hb
  exact ⟨z, rfl⟩
lemma absolute_openEmbedding_chart_analytic
    (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension d Y.hom]
    [Etale i.left] (hi : IsOpenEmbedding (Point.map i)) (b : ComplexPoint Y) :
    let e := (localChart X d (Point.map i b)).symm.trans
      ((localChart Y d b).lift_openEmbedding hi)
    AnalyticAt ℂ e (localChart X d (Point.map i b) (Point.map i b)) ∧
    AnalyticAt ℂ e.symm (e (localChart X d (Point.map i b) (Point.map i b))) := by
  let C := localChart X d (Point.map i b)
  let D := localChart Y d b
  let e := C.symm.trans (D.lift_openEmbedding hi)
  have hb : D b ∈ e.symm.source := by
    refine ⟨D.map_source (mem_localChart_source Y d b), ?_⟩
    change Point.map i (D.symm (D b)) ∈ C.source
    rw [D.left_inv (mem_localChart_source Y d b)]
    exact mem_localChart_source X d (Point.map i b)
  have he : e.symm (D b) = C (Point.map i b) := by
    change C (Point.map i (D.symm (D b))) = _
    rw [D.left_inv (mem_localChart_source Y d b)]
  have he' : e (C (Point.map i b)) = D b := by
    rw [← he]
    exact e.symm.left_inv hb
  have ha : AnalyticAt ℂ e.symm (D b) :=
    analyticAt_inclusionInComplexCharts X Y i d d b
  have hd := ccm5_etale_chart_derivative_bijective Y X i d d b
  let L := ContinuousLinearEquiv.ofBijective
    (fderiv ℂ (inclusionInComplexCharts X Y i d d b) (D b)) (LinearMap.ker_eq_bot.mpr hd.1) (LinearMap.range_eq_top.mpr hd.2)
  have hinv := e.symm.analyticAt_symm' (i := L) hb ha rfl
  change AnalyticAt ℂ e (C (Point.map i b)) ∧ AnalyticAt ℂ e.symm (e (C (Point.map i b)))
  refine ⟨?_, ?_⟩
  · simpa only [OpenPartialHomeomorph.symm_symm, he] using hinv
  · rwa [he']
lemma absolute_lifted_flatteningChart_analytic
    (X Y O : Over (Spec ↧ℂ)) (i : Y ⟶ X) (j : X ⟶ O) (m d : ℕ)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension d O.hom] [IsClosedImmersion i.left]
    [Etale j.left] (hj : IsOpenEmbedding (Point.map j)) (z : ComplexPoint Y) :
    let e := (closedImmersionHolomorphicFlatteningChart X Y i m d z).lift_openEmbedding hj
    let C := localChart O d (Point.map j (Point.map i z))
    AnalyticAt ℂ (C.symm.trans e) (C (Point.map j (Point.map i z))) ∧
    AnalyticAt ℂ (C.symm.trans e).symm (e (Point.map j (Point.map i z))) := by
  let b := Point.map i z
  let C := localChart O d (Point.map j b)
  let D := localChart X d b
  let A := closedImmersionNormalCoordinateChange X Y i m d z
  let e₀ := closedImmersionHolomorphicFlatteningChart X Y i m d z
  let e := e₀.lift_openEmbedding hj
  let t := C.symm.trans (D.lift_openEmbedding hj)
  have hb : b ∈ e₀.source := mem_smoothClosedSupportChartOpen X Y i m d z
  have hA : AnalyticAt ℂ A (D b) ∧ AnalyticAt ℂ A.symm (e₀ b) :=
    ((OpenPartialHomeomorph.biAnalyticRestrict_mem_source_iff _ _).mp hb.1.2).2
  have ht := absolute_openEmbedding_chart_analytic O X j d hj b
  have htval : t (C (Point.map j b)) = D b := by
    change (D.lift_openEmbedding hj) (C.symm (C (Point.map j b))) = _
    rw [C.left_inv (mem_localChart_source O d (Point.map j b)),
      OpenPartialHomeomorph.lift_openEmbedding_apply]
  have hcenter : C (Point.map j b) ∈ t.source := by
    refine ⟨C.map_source (mem_localChart_source O d (Point.map j b)), ?_⟩
    change C.symm (C (Point.map j b)) ∈ (D.lift_openEmbedding hj).source
    rw [C.left_inv (mem_localChart_source O d (Point.map j b))]
    exact ⟨b, mem_localChart_source X d b, rfl⟩
  have heval : e (Point.map j b) = e₀ b := OpenPartialHomeomorph.lift_openEmbedding_apply _ _
  have hAval : A.symm (e₀ b) = D b := A.left_inv hb.1.2.1
  change AnalyticAt ℂ (C.symm.trans e) (C (Point.map j b)) ∧
    AnalyticAt ℂ (C.symm.trans e).symm (e (Point.map j b))
  constructor
  · have hcomp : AnalyticAt ℂ (A ∘ t) (C (Point.map j b)) :=
      (htval.symm ▸ hA.1).comp ht.1
    apply hcomp.congr
    filter_upwards [t.open_source.mem_nhds hcenter] with v hv
    obtain ⟨y, hy, heq⟩ := hv.2
    change Point.map j y = C.symm v at heq
    change A ((D.lift_openEmbedding hj) (C.symm v)) = e (C.symm v)
    rw [← heq, OpenPartialHomeomorph.lift_openEmbedding_apply,
      OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
  · rw [heval]
    have hti : AnalyticAt ℂ t.symm (A.symm (e₀ b)) := by
      rw [hAval, ← htval]
      exact ht.2
    exact hti.comp hA.2

set_option backward.isDefEq.respectTransparency false in
lemma absolute_componentClass_germ_exists_normalChart
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (q : ℕ) (x : X.left) (hx : Order.coheight x = q)
    (a : ComplexPoint X) (ha : a ∈ cycleComponentSmoothSupportAmbientOpen X x)
    (haS : a ∈ cycleComponentSupport X x) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint X)
        ((Fin (dim X.left - q) → ℂ) × (Fin q → ℂ)))
      (he : ∀ y ∈ e.source, y ∈ cycleComponentSupport X x ↔ (e y).2 = 0)
      (hae : a ∈ e.source),
      ccm5_supportGerm X (cycleComponentAnalyticClosedSupport X x) (2 * q) a
        (cycleComponentSupportedInjectiveClass X x hx) =
      supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
        (cycleComponentSupport X x) (2 * q) ⟨e.source, e.open_source⟩ a hae
        (chartNormalProjectionCoclass (Fin (dim X.left - q) → ℂ) q e
          (cycleComponentSupport X x) he e.source (le_refl _)) ∧
      AnalyticAt ℂ ((localChart X (dim X.left) a).symm.trans e)
        (localChart X (dim X.left) a a) ∧
      AnalyticAt ℂ ((localChart X (dim X.left) a).symm.trans e).symm (e a) := by
  obtain ⟨z, rfl⟩ := absolute_component_smoothLift_point X x a ha haS
  have := cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
  have h := absolute_smoothClosedSupportCoclass_ambient_chart
    (cycleComponentSmoothLocusAmbientOpenOver X x) (cycleComponentSmoothLocusOver X x)
    (cycleComponentSmoothLocusClosedLiftOver X x) (dim X.left - q) (dim X.left) z
    (cycleComponentSmoothClosedLiftAmbientMap X x)
    (cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x)
    (cycleComponentSupport X x) (cycleComponentSmoothClosedLiftAmbientMap_support X x)
    (cycleComponentSmoothSupportAmbientOpen X x)
    (cycleComponentSmoothClosedLiftAmbientMap_imageOpen X x)
  obtain ⟨e, heq, he, hae, hg⟩ := h
  have : Etale (openInclusion X (cycleComponentSmoothLocusAmbientOpen X x)).left := by
    change Etale (cycleComponentSmoothLocusAmbientOpen X x).ι
    infer_instance
  have hA := absolute_lifted_flatteningChart_analytic
    (cycleComponentSmoothLocusAmbientOpenOver X x) (cycleComponentSmoothLocusOver X x) X
    (cycleComponentSmoothLocusClosedLiftOver X x)
    (openInclusion X (cycleComponentSmoothLocusAmbientOpen X x))
    (dim X.left - q) (dim X.left)
    (cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x) z
  rw [← heq] at hA
  rw [ccm5_componentClass_normalized_germ X q x hx _ ha]
  unfold cycleComponentSmoothSupportCoclassSection cycleComponentSmoothClosedLiftCoclassSection
  have hcod := cycleComponentSmoothClosedLift_codimension X x hx
  generalize_proofs at *
  generalize hm : dim X.left - q = m at *
  cases hcod
  exact ⟨e, he, hae, hg, hA⟩

set_option backward.isDefEq.respectTransparency false in
lemma absolute_supportGerm_exists_restrict_eq
    (X : TopCat.{0}) (S : Set X) (n : ℕ) {U V : Opens X}
    (x : X) (hxU : x ∈ U) (hxV : x ∈ V)
    (a : RelativeCohomology ℚ (neighborhoodSupportComplementPair (U : Set X) S) n)
    (b : RelativeCohomology ℚ (neighborhoodSupportComplementPair (V : Set X) S) n)
    (h : supportRelativeCohomologyGerm X S n U x hxU a =
      supportRelativeCohomologyGerm X S n V x hxV b) :
    ∃ (W : Opens X) (_hxW : x ∈ W) (hWU : W ≤ U) (hWV : W ≤ V),
      relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hWU S) a =
      relativeCohomologyMap ℚ n (neighborhoodSupportInclusionPairMap hWV S) b := by
  let P := supportRelativeCohomologyPresheaf X S n
  let η := supportRelativeCohomologyToSheaf X S n
  have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map η) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat P
  have h' : P.germ U x hxU a = P.germ V x hxV b := by
    apply (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map η)).1
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact h
  obtain ⟨W, hxW, iU, iV, he⟩ := P.germ_eq x hxU hxV a b h'
  exact ⟨W, hxW, leOfHom iU, leOfHom iV, he⟩
set_option backward.isDefEq.respectTransparency false in
lemma absolute_componentClass_restrict_normalChart
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (q : ℕ) (x : X.left) (hx : Order.coheight x = q)
    (a : ComplexPoint X) (ha : a ∈ cycleComponentSmoothSupportAmbientOpen X x)
    (haS : a ∈ cycleComponentSupport X x) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint X)
        ((Fin (dim X.left - q) → ℂ) × (Fin q → ℂ)))
      (he : ∀ y ∈ e.source, y ∈ cycleComponentSupport X x ↔ (e y).2 = 0),
      a ∈ e.source ∧
      AnalyticAt ℂ ((localChart X (dim X.left) a).symm.trans e)
        (localChart X (dim X.left) a a) ∧
      AnalyticAt ℂ ((localChart X (dim X.left) a).symm.trans e).symm (e a) ∧
      ∃ (W : Opens (ComplexPoint X)) (_haW : a ∈ W) (hWe : (W : Set (ComplexPoint X)) ⊆ e.source),
        relativeCohomologyMap ℚ (2 * q)
          (neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint X)) ⊆ Set.univ from Set.subset_univ _)
            (cycleComponentSupport X x))
          (supportedSingularClass X (cycleComponentAnalyticClosedSupport X x) (2 * q)
            (cycleComponentSupportedInjectiveClass X x hx)) =
        chartNormalProjectionCoclass (Fin (dim X.left - q) → ℂ) q e
          (cycleComponentSupport X x) he W hWe := by
  obtain ⟨e, he, hae, hg, heA, heI⟩ := absolute_componentClass_germ_exists_normalChart X q x hx a ha haS
  obtain ⟨W, haW, hWU, hWV, hW⟩ :=
    absolute_supportGerm_exists_restrict_eq (TopCat.of (ComplexPoint X))
      (cycleComponentSupport X x) (2 * q) a (show a ∈ (⊤ : Opens (ComplexPoint X)) from trivial)
      hae _ _ hg
  refine ⟨e, he, hae, heA, heI, W, haW, hWV, ?_⟩
  exact hW.trans (chartNormalProjectionCoclass_restrict (Fin (dim X.left - q) → ℂ)
    q e (cycleComponentSupport X x) he hWV (le_refl _))


open scoped Manifold ContDiff in
lemma componentClass_holomorphic_normalChart
    (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (k : ℕ) (x : X.left) (hx : Order.coheight x = k)
    (a : ComplexPoint X) (ha : a ∈ cycleComponentSmoothSupportAmbientOpen X x)
    (haS : a ∈ cycleComponentSupport X x) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint X)
        ((Fin (dim X.left - k) → ℂ) × (Fin k → ℂ)))
      (he : ∀ y ∈ e.source, y ∈ cycleComponentSupport X x ↔ (e y).2 = 0),
      a ∈ e.source ∧ a3b4_IsHolChart X.hom e ∧
      ∃ (W : Opens (ComplexPoint X)) (_haW : a ∈ W) (hWe : (W : Set (ComplexPoint X)) ⊆ e.source),
        relativeCohomologyMap ℚ (2 * k)
          (neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint X)))
            (cycleComponentSupport X x))
          (supportedSingularClass X (cycleComponentAnalyticClosedSupport X x) (2 * k)
            (cycleComponentSupportedInjectiveClass X x hx)) =
        chartNormalProjectionCoclass (Fin (dim X.left - k) → ℂ) k e
          (cycleComponentSupport X x) he W hWe := by
  obtain ⟨e, he, hae, hA, _, W, haW, hWe, hW⟩ :=
    absolute_componentClass_restrict_normalChart X k x hx a ha haS
  have hMD : ContMDiffAt 𝓘(ℂ, Fin (dim X.left) → ℂ)
      𝓘(ℂ, (Fin (dim X.left - k) → ℂ) × (Fin k → ℂ)) ω e a := by
    rw [contMDiffAt_iff_source]
    simp only [extChartAt_coe_symm, extChartAt_coe, chartAt_eq_localChart,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
      Function.comp_id, Function.id_comp, id_eq]
    change ContMDiffWithinAt 𝓘(ℂ, Fin (dim X.left) → ℂ)
      𝓘(ℂ, (Fin (dim X.left - k) → ℂ) × (Fin k → ℂ)) ω
      (fun v => e ((localChart X (dim X.left) a).symm v)) Set.univ _
    rw [contMDiffWithinAt_univ]
    exact hA.contDiffAt.contMDiffAt
  obtain ⟨U, hU, haU, hhol⟩ :=
    a3b4a_classLocal_exists_holomorphic_restriction X (dim X.left) (dim X.left - k) k e a hae hMD
  let e' := e.restrOpen U hU
  have he' : ∀ y ∈ e'.source, y ∈ cycleComponentSupport X x ↔ (e' y).2 = 0 :=
    fun y hy => he y hy.1
  let V := W ⊓ (⟨U, hU⟩ : Opens (ComplexPoint X))
  have hVe : (V : Set (ComplexPoint X)) ⊆ e'.source := fun y hy => ⟨hWe hy.1, hy.2⟩
  refine ⟨e', he', ⟨hae, haU⟩, hhol, V, ⟨haW, haU⟩, hVe, ?_⟩
  have hn := congrArg (relativeCohomologyMap ℚ (2 * k)
    (neighborhoodSupportInclusionPairMap (show V ≤ W from inf_le_left)
      (cycleComponentSupport X x))) hW
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp] at hn
  exact hn.trans (chartNormalProjectionCoclass_restrict (Fin (dim X.left - k) → ℂ)
    k e (cycleComponentSupport X x) he (show V ≤ W from inf_le_left) hWe)

end AlgebraicGeometry.SingularCycles
