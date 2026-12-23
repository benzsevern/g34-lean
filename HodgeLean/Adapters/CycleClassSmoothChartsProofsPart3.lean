module

public import HodgeLean.Adapters.CycleClassFlatComparisonCore
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenSheafification
public import HodgeLean.Adapters.CycleClassSmoothChartsDefs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse
public import HodgeLean.Adapters.CycleClassSmoothChartsProofsPart2

@[expose] public section

noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory.Limits
open Filter Topology

open HodgeLean.RealDefs AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Adapters

attribute [local instance] overSpecAlgebra

local instance ccm5_relHGroupPart3 (T : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat T)
    (U V : Opens T) (f : U ⟶ V) (n : ℕ) :
    AddCommGroup (CategoryTheory.Sheaf.relH F n f) :=
  CategoryTheory.Abelian.Ext.instAddCommGroup

theorem CycleClassSmoothChartsProofsPart3.ccm5_primeGoodOpen_component_neighborhood
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ∃ U : Opens (ComplexPoint X), a.1 ∈ U ∧ U ≤ ccm5_primeGoodOpen f x ∧
      ∀ b ∈ U, b ∈ ccm4_inverseAnalyticSupport f
        (cycleComponentAnalyticClosedSupport Z x) ↔
        b ∈ cycleComponentAnalyticClosedSupport X z.1 := by
  classical
  have hothers : ∀ᶠ b in 𝓝 a.1,
      ∀ w : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
        w ≠ z → b ∉ cycleComponentAnalyticClosedSupport X w.1 := by
    rw [Filter.eventually_all]
    intro w
    by_cases hw : w = z
    · exact Filter.Eventually.of_forall (fun _ h => (h hw).elim)
    · have hij : (ccm5_primeEnumeration f x).symm z ≠
          (ccm5_primeEnumeration f x).symm w := by
        intro h
        exact hw ((ccm5_primeEnumeration f x).symm.injective h).symm
      have hn := CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_component_disjoint f x a _ _ hij
      simp only [Equiv.apply_symm_apply] at hn
      have hn' : ∀ᶠ b in 𝓝 a.1, b ∉ cycleComponentAnalyticClosedSupport X w.1 :=
        (cycleComponentAnalyticClosedSupport X w.1).isClosed.isOpen_compl.mem_nhds (hn hz)
      exact hn'.mono (fun _ hb _ => hb)
  have hgood : ∀ᶠ b in 𝓝 a.1, b ∈ ccm5_primeGoodOpen f x :=
    (ccm5_primeGoodOpen f x).isOpen.mem_nhds a.2
  obtain ⟨U, hU, hopen, haU⟩ := mem_nhds_iff.mp (hgood.and hothers)
  refine ⟨⟨U, hopen⟩, haU, fun b hb => (hU hb).1, fun b hb => ?_⟩
  constructor
  · intro h
    change b ∈ (ccm4_inverseAnalyticSupport f
      (cycleComponentAnalyticClosedSupport Z x) : Set (ComplexPoint X)) at h
    rw [ccm5_inverseAnalyticSupport_eq_component_union_aux] at h
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp h
    by_cases he : w = z
    · subst w
      exact hw
    · exact ((hU hb).2 w he hw).elim
  · intro hz'
    change b ∈ (ccm4_inverseAnalyticSupport f
      (cycleComponentAnalyticClosedSupport Z x) : Set (ComplexPoint X))
    rw [ccm5_inverseAnalyticSupport_eq_component_union_aux]
    exact Set.mem_iUnion.mpr ⟨z, hz'⟩

set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_smoothClosedSupportCoclass_germ_eq_normalChart
    (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (m d : ℕ)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsClosedImmersion i.left] (z : ComplexPoint Y)
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin m → ℂ) × (Fin (d - m) → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ Set.range (Point.map i) ↔ (e y).2 = 0)
    (he : Point.map i z ∈ e.source)
    (ht : AnalyticAt ℂ
      ((closedImmersionHolomorphicFlatteningChart X Y i m d z).symm.trans e)
      (closedImmersionHolomorphicFlatteningChart X Y i m d z (Point.map i z)))
    (hti : AnalyticAt ℂ
      ((closedImmersionHolomorphicFlatteningChart X Y i m d z).symm.trans e).symm
      (((closedImmersionHolomorphicFlatteningChart X Y i m d z).symm.trans e)
        (closedImmersionHolomorphicFlatteningChart X Y i m d z (Point.map i z)))) :
    (smoothClosedSupportCoclassSheaf X Y i m d).presheaf.Γgerm (Point.map i z)
      (smoothClosedSupportCoclassSection X Y i m d) =
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (Set.range (Point.map i)) (2 * (d - m)) ⟨e.source, e.open_source⟩
      (Point.map i z) he
      (chartNormalProjectionCoclass (Fin m → ℂ) (d - m) e
        (Set.range (Point.map i)) hS e.source (le_refl _)) := by
  rw [smoothClosedSupportCoclassSection_germ,
    smoothClosedSupportCoclassStalk_eq_chartGerm X Y i m d z _
      (mem_smoothClosedSupportChartOpen X Y i m d z)]
  obtain ⟨W, hW, hW', hxW, hclasses⟩ :=
    exists_open_chartNormalProjectionCoclass_eq (d - m)
      (closedImmersionHolomorphicFlatteningChart X Y i m d z) e
      (Set.range (Point.map i))
      (closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z)
      hS (Point.map i z) (mem_smoothClosedSupportChartOpen X Y i m d z)
      ((closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z _
        (mem_smoothClosedSupportChartOpen X Y i m d z)).mp ⟨z, rfl⟩) he ht hti
  apply supportRelativeCohomologyGerm_eq_of_restrict_eq
    (TopCat.of (ComplexPoint X)) (Set.range (Point.map i)) (2 * (d - m))
    hW hW' (Point.map i z) hxW
  exact (chartNormalProjectionCoclass_restrict (Fin m → ℂ) (d - m)
    (closedImmersionHolomorphicFlatteningChart X Y i m d z)
    (Set.range (Point.map i))
    (closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z)
    hW (le_refl _)).trans (hclasses.trans
      (chartNormalProjectionCoclass_restrict (Fin m → ℂ) (d - m)
        e (Set.range (Point.map i)) hS hW' (le_refl _)).symm)


set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem ccm5_supportOpenIso_toSheaf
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
private theorem ccm5_smoothClosedSupportCoclass_restrict_chart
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
private theorem ccm5_smoothClosedSupportCoclass_openImage_chart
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
    (NatTrans.congr_app (ccm5_supportOpenIso_toSheaf f hf S
      (Set.range (Point.map i)) hS (2 * (d - m)))
      (Opposite.op (smoothClosedSupportChartOpen X Y i m d z)))
    (smoothClosedSupportChartCoclass X Y i m d z
      (smoothClosedSupportChartOpen X Y i m d z) (le_refl _))
  change _ = _ at hn
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ccm5_smoothClosedSupportCoclass_restrict_chart] at hn
  exact hn.symm.trans hu


set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_smoothClosedSupportCoclass_transported_germ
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
  rw [ccm5_smoothClosedSupportCoclass_openImage_chart] at h
  exact h.symm


set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_chartNormalProjectionCoclass_openImage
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
  apply CycleClassSmoothChartsProofsPart2.ccm5_chartNormalProjectionCoclass_pullback
  intro y
  change (e.lift_openEmbedding hf (f y.1)).2 = (e y.1).2
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]


theorem CycleClassSmoothChartsProofsPart3.ccm5_product_normal_chart
    {E F G K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (c : ℕ) (g : E → F) (φ : OpenPartialHomeomorph E (F × K))
    (hφg : ∀ y, (φ y).1 = g y)
    (d : OpenPartialHomeomorph F (G × (Fin c → ℂ)))
    (S : Set F) (hS : ∀ y ∈ d.source, y ∈ S ↔ (d y).2 = 0)
    (a : E) (ha : a ∈ φ.source) (hga : g a ∈ d.source)
    (hφ : AnalyticAt ℂ φ a) (hφi : AnalyticAt ℂ φ.symm (φ a))
    (hd : AnalyticAt ℂ d (g a)) (hdi : AnalyticAt ℂ d.symm (d (g a))) :
    ∃ e : OpenPartialHomeomorph E ((G × K) × (Fin c → ℂ)),
      a ∈ e.source ∧ (∀ y, (e y).2 = (d (g y)).2) ∧
      (∀ y ∈ e.source, y ∈ g ⁻¹' S ↔ (e y).2 = 0) ∧
      AnalyticAt ℂ e a ∧ AnalyticAt ℂ e.symm (e a) := by
  let p := d.prod (OpenPartialHomeomorph.refl K)
  let r : ((G × (Fin c → ℂ)) × K) ≃L[ℂ] ((G × K) × (Fin c → ℂ)) :=
    (ContinuousLinearEquiv.prodAssoc ℂ G (Fin c → ℂ) K).trans
      (((ContinuousLinearEquiv.refl ℂ G).prodCongr
        (ContinuousLinearEquiv.prodComm ℂ (Fin c → ℂ) K)).trans
          (ContinuousLinearEquiv.prodAssoc ℂ G K (Fin c → ℂ)).symm)
  let e := (φ.trans p).trans r.toHomeomorph.toOpenPartialHomeomorph
  have hpa : φ a ∈ p.source := ⟨(hφg a).symm ▸ hga, Set.mem_univ _⟩
  have hea : a ∈ e.source := ⟨⟨ha, hpa⟩, Set.mem_univ _⟩
  have hen : ∀ y, (e y).2 = (d (g y)).2 := by
    intro y
    change (d (φ y).1).2 = _
    rw [hφg]
  have hp : AnalyticAt ℂ p (φ a) :=
    (show AnalyticAt ℂ d (φ a).1 from (hφg a).symm ▸ hd).comp analyticAt_fst |>.prod
      analyticAt_snd
  have hdi' : AnalyticAt ℂ d.symm (p (φ a)).1 := by
    change AnalyticAt ℂ d.symm (d (φ a).1)
    rw [hφg]
    exact hdi
  have hpi : AnalyticAt ℂ p.symm (p (φ a)) :=
    (hdi'.comp (f := Prod.fst) (x := p (φ a)) analyticAt_fst).prod analyticAt_snd
  refine ⟨e, hea, hen, ?_, ?_, ?_⟩
  · intro y hy
    rw [hen]
    exact hS (g y) ((hφg y) ▸ hy.1.2.1)
  · exact (r.toContinuousLinearMap.analyticAt _).comp (hp.comp hφ)
  · have hpir : AnalyticAt ℂ p.symm (r.symm (r (p (φ a)))) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hpi
    have hφir : AnalyticAt ℂ φ.symm (p.symm (r.symm (r (p (φ a))))) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply, p.left_inv hpa] using hφi
    exact hφir.comp (f := fun w => p.symm (r.symm w)) (x := r (p (φ a)))
      (hpir.comp (f := r.symm) (x := r (p (φ a)))
        (r.symm.toContinuousLinearMap.analyticAt _))


set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_smoothClosedSupportCoclass_ambient_chart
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
  have h := ccm5_smoothClosedSupportCoclass_transported_germ X Y i m d z f hf S hS U hU
  convert h using 1
  congr 1
  exact (ccm5_chartNormalProjectionCoclass_openImage (d - m) f hf e₀
    (Set.range (Point.map i)) S hS
    (closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z) he
    e₀.source (le_refl _)).symm
private theorem ccm5_component_smoothLift_point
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
private theorem ccm5_openEmbedding_chart_analytic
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
  have hd := ccm5_etale_chart_derivative_bijective_aux Y X i d d b
  let L := ContinuousLinearEquiv.ofBijective
    (fderiv ℂ (inclusionInComplexCharts X Y i d d b) (D b)) (LinearMap.ker_eq_bot.mpr hd.1) (LinearMap.range_eq_top.mpr hd.2)
  have hinv := e.symm.analyticAt_symm' (i := L) hb ha rfl
  change AnalyticAt ℂ e (C (Point.map i b)) ∧ AnalyticAt ℂ e.symm (e (C (Point.map i b)))
  refine ⟨?_, ?_⟩
  · simpa only [OpenPartialHomeomorph.symm_symm, he] using hinv
  · rwa [he']
private theorem ccm5_lifted_flatteningChart_analytic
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
  have ht := ccm5_openEmbedding_chart_analytic O X j d hj b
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
private theorem ccm5_componentClass_germ_exists_normalChart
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
  obtain ⟨z, rfl⟩ := ccm5_component_smoothLift_point X x a ha haS
  have := cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
  have h := ccm5_smoothClosedSupportCoclass_ambient_chart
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
  have hA := ccm5_lifted_flatteningChart_analytic
    (cycleComponentSmoothLocusAmbientOpenOver X x) (cycleComponentSmoothLocusOver X x) X
    (cycleComponentSmoothLocusClosedLiftOver X x)
    (openInclusion X (cycleComponentSmoothLocusAmbientOpen X x))
    (dim X.left - q) (dim X.left)
    (cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x) z
  rw [← heq] at hA
  rw [ccm5_componentClass_normalized_germ_aux X q x hx _ ha]
  unfold cycleComponentSmoothSupportCoclassSection cycleComponentSmoothClosedLiftCoclassSection
  have hcod := cycleComponentSmoothClosedLift_codimension X x hx
  generalize_proofs at *
  generalize hm : dim X.left - q = m at *
  cases hcod
  exact ⟨e, he, hae, hg, hA⟩

set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_supportGerm_exists_restrict_eq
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
theorem CycleClassSmoothChartsProofsPart3.ccm5_componentClass_restrict_normalChart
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
  obtain ⟨e, he, hae, hg, heA, heI⟩ := ccm5_componentClass_germ_exists_normalChart X q x hx a ha haS
  obtain ⟨W, haW, hWU, hWV, hW⟩ :=
    ccm5_supportGerm_exists_restrict_eq (TopCat.of (ComplexPoint X))
      (cycleComponentSupport X x) (2 * q) a (show a ∈ (⊤ : Opens (ComplexPoint X)) from trivial)
      hae _ _ hg
  refine ⟨e, he, hae, heA, heI, W, haW, hWV, ?_⟩
  exact hW.trans (chartNormalProjectionCoclass_restrict (Fin (dim X.left - q) → ℂ)
    q e (cycleComponentSupport X x) he hWV (le_refl _))

private theorem ccm5_formallySmooth_of_retract
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FormallySmooth R B]
    (i : A →ₐ[R] B) (r : B →ₐ[R] A) (h : r.comp i = AlgHom.id R A) :
    Algebra.FormallySmooth R A := by
  apply Algebra.FormallySmooth.of_split r ((Ideal.Quotient.mkₐ R _).comp i)
  ext a
  exact AlgHom.congr_fun h a

private theorem ccm5_formallySmooth_ringHom_of_retract
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (a : R →+* A) (i : A →+* B) (r : B →+* A)
    (h : r.comp i = RingHom.id A) (hi : (i.comp a).FormallySmooth) :
    a.FormallySmooth := by
  algebraize [a, i.comp a]
  let i' : A →ₐ[R] B := { i with commutes' := fun _ => rfl }
  let r' : B →ₐ[R] A :=
    { r with commutes' := fun x => RingHom.congr_fun h (a x) }
  exact ccm5_formallySmooth_of_retract i' r' (AlgHom.ext (RingHom.congr_fun h))

set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_smoothLocus_of_section
    {X Y S : Scheme} (f : X ⟶ Y) (g : Y ⟶ S) (s : Y ⟶ X)
    [LocallyOfFinitePresentation g] [LocallyOfFinitePresentation (f ≫ g)]
    (hs : s ≫ f = 𝟙 Y) (y : Y) (hy : s y ∈ (f ≫ g).smoothLocus) :
    y ∈ g.smoothLocus := by
  have he : f (s y) = y := by
    exact congrArg (fun k : Y ⟶ Y => k y) hs
  let e := Y.presheaf.stalkCongr (Inseparable.of_eq he)
  let eS := S.presheaf.stalkCongr (Inseparable.of_eq (congrArg g he))
  let i := e.inv ≫ f.stalkMap (s y)
  have hir : i ≫ s.stalkMap y = 𝟙 _ := by
    dsimp only [i]
    rw [Category.assoc, ← Scheme.Hom.stalkMap_comp,
      Scheme.Hom.stalkMap_congr_hom _ _ hs, Scheme.Hom.stalkMap_id]
    change e.inv ≫ e.hom ≫ 𝟙 _ = 𝟙 _
    simp only [Category.comp_id, e.inv_hom_id]
  have hc : g.stalkMap y ≫ i = eS.inv ≫ (f ≫ g).stalkMap (s y) := by
    have h := g.stalkMap_congr_point (f (s y)) y he
    change g.stalkMap (f (s y)) ≫ e.hom = eS.hom ≫ g.stalkMap y at h
    calc
      g.stalkMap y ≫ i =
          eS.inv ≫ (eS.hom ≫ g.stalkMap y) ≫ e.inv ≫ f.stalkMap (s y) := by
            simp only [i, ← Category.assoc, eS.inv_hom_id, Category.id_comp]
      _ = eS.inv ≫ (g.stalkMap (f (s y)) ≫ e.hom) ≫ e.inv ≫
          f.stalkMap (s y) := by rw [h]
      _ = eS.inv ≫ (f ≫ g).stalkMap (s y) := by
        simp only [Scheme.Hom.stalkMap_comp, Category.assoc, e.hom_inv_id_assoc]
  apply ccm5_formallySmooth_ringHom_of_retract (g.stalkMap y).hom i.hom
    (s.stalkMap y).hom
  · exact congrArg CommRingCat.Hom.hom hir
  · change (g.stalkMap y ≫ i).hom.FormallySmooth
    rw [hc, CommRingCat.hom_comp]
    exact (RingHom.FormallySmooth.of_bijective
      ((ConcreteCategory.bijective_of_isIso eS.inv))).comp hy

theorem CycleClassSmoothChartsProofsPart3.ccm5_inverseSupport_eq_component_union
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (x : Z.left) :
    ((ccm3_inverseIdeal f.left x).support : Set X.left) =
      ⋃ z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
        closure ({z.1} : Set X.left) := by
  let I := ccm3_inverseIdeal f.left x
  have hrange : Set.range I.subschemeι = f.left ⁻¹' closure ({x} : Set Z.left) := by
    rw [I.range_subschemeι]
    simp only [I, ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap,
      ccm3_primeIdeal]
    rfl
  ext a
  rw [ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap]
  change f.left a ∈ closure ({x} : Set Z.left) ↔ _
  constructor
  · intro ha
    have har : a ∈ Set.range I.subschemeι := by
      rw [hrange]
      exact ha
    obtain ⟨b, hb⟩ := har
    let C := irreducibleComponent b
    have hC : C ∈ irreducibleComponents I.subscheme :=
      irreducibleComponent_mem_irreducibleComponents b
    let y := hC.1.genericPoint
    have hy : closure ({y} : Set I.subscheme) = C :=
      hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)
    have hz : ccm3_flatPullbackPrime f.left x (I.subschemeι y) ≠ 0 :=
      (ccm3_flatPullbackPrime_support f x _).mpr ⟨y, rfl, hy ▸ hC⟩
    apply Set.mem_iUnion.mpr
    refine ⟨⟨I.subschemeι y, hz⟩, ?_⟩
    change a ∈ closure ({I.subschemeι y} : Set X.left)
    rw [← hb]
    have hbc : b ∈ closure ({y} : Set I.subscheme) := hy.symm ▸ mem_irreducibleComponent
    have him := image_closure_subset_closure_image I.subschemeι.continuous
      (s := ({y} : Set I.subscheme))
    simpa only [Set.image_singleton] using him ⟨b, hbc, rfl⟩
  · intro ha
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp ha
    obtain ⟨y, heq, hy⟩ := (ccm3_flatPullbackPrime_support f x z.1).mp z.2
    change a ∈ closure ({z.1} : Set X.left) at hz
    have hclosed : IsClosed (f.left ⁻¹' closure ({x} : Set Z.left)) :=
      isClosed_closure.preimage f.left.continuous
    apply (hclosed.closure_subset_iff.mpr ?_) hz
    rw [Set.singleton_subset_iff, ← heq, ← hrange]
    exact ⟨y, rfl⟩

private theorem ccm5_primeGoodOpen_component_zariski_neighborhood
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ∃ U : X.left.Opens, a.1.underlying ∈ U ∧
      U ≤ cycleComponentSmoothLocusAmbientOpen X z.1 ∧
      ∀ b ∈ U, b ∈ (ccm3_inverseIdeal f.left x).support ↔
        b ∈ closure ({z.1} : Set X.left) := by
  classical
  have hothers : ∀ᶠ b in 𝓝 a.1.underlying,
      ∀ w : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
        w ≠ z → b ∉ closure ({w.1} : Set X.left) := by
    rw [Filter.eventually_all]
    intro w
    by_cases hw : w = z
    · exact Filter.Eventually.of_forall (fun _ h => (h hw).elim)
    · have hij : (ccm5_primeEnumeration f x).symm z ≠
          (ccm5_primeEnumeration f x).symm w := by
        intro h
        exact hw ((ccm5_primeEnumeration f x).symm.injective h).symm
      have hn := CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_component_disjoint f x a _ _ hij
      simp only [Equiv.apply_symm_apply] at hn
      have hn' : ∀ᶠ b in 𝓝 a.1.underlying, b ∉ closure ({w.1} : Set X.left) :=
        isClosed_closure.isOpen_compl.mem_nhds (hn hz)
      exact hn'.mono (fun _ hb _ => hb)
  have hs := CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_mem_smoothSupport f x a ((ccm5_primeEnumeration f x).symm z)
  simp only [Equiv.apply_symm_apply] at hs
  have hs' : a.1.underlying ∈ cycleComponentSmoothLocusAmbientOpen X z.1 := hs
  have hgood : ∀ᶠ b in 𝓝 a.1.underlying,
      b ∈ cycleComponentSmoothLocusAmbientOpen X z.1 :=
    (cycleComponentSmoothLocusAmbientOpen X z.1).isOpen.mem_nhds hs'
  obtain ⟨U, hU, hopen, haU⟩ := mem_nhds_iff.mp (hgood.and hothers)
  refine ⟨⟨U, hopen⟩, haU, fun b hb => (hU hb).1, fun b hb => ?_⟩
  change b ∈ ((ccm3_inverseIdeal f.left x).support : Set X.left) ↔ _
  rw [CycleClassSmoothChartsProofsPart3.ccm5_inverseSupport_eq_component_union]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp h
    by_cases he : w = z
    · subst w
      exact hw
    · exact ((hU hb).2 w he hw).elim
  · intro hz'
    exact Set.mem_iUnion.mpr ⟨z, hz'⟩

private theorem ccm5_reduced_ker_eq_vanishingIdeal
    {X Y : Scheme} [IsReduced X] (f : X ⟶ Y) :
    f.ker = Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure (Set.range f)) := by
  rw [← Scheme.IdealSheafData.map_bot,
    ← X.nilradical_eq_bot, ← Scheme.IdealSheafData.vanishingIdeal_top,
    Scheme.IdealSheafData.map_vanishingIdeal]
  congr 2
  exact Set.image_univ

private theorem ccm5_reducedIdeal_eq_of_support_eq
    {X : Scheme} (I J : X.IdealSheafData)
    [IsReduced I.subscheme] [IsReduced J.subscheme]
    (h : I.support = J.support) : I = J := by
  rw [← I.ker_subschemeι, ← J.ker_subschemeι,
    ccm5_reduced_ker_eq_vanishingIdeal, ccm5_reduced_ker_eq_vanishingIdeal,
    I.range_subschemeι, J.range_subschemeι, h]

private theorem ccm5_reducedIdeal_comap_open
    {X : Scheme} (I : X.IdealSheafData) [IsReduced I.subscheme] (U : X.Opens) :
    IsReduced (I.comap U.ι).subscheme := by
  let P := CategoryTheory.Limits.pullback U.ι I.subschemeι
  have : IsReduced P :=
    isReduced_of_isOpenImmersion (CategoryTheory.Limits.pullback.snd U.ι I.subschemeι)
  exact ObjectProperty.prop_of_iso (fun Y : Scheme => IsReduced Y)
    (I.comapIso U.ι).symm inferInstance

private theorem ccm5_reducedIdeal_comap_eq_of_support_eq
    {X : Scheme} (I J : X.IdealSheafData)
    [IsReduced I.subscheme] [IsReduced J.subscheme]
    (U : X.Opens) (h : ∀ b ∈ U, b ∈ I.support ↔ b ∈ J.support) :
    I.comap U.ι = J.comap U.ι := by
  letI := ccm5_reducedIdeal_comap_open I U
  letI := ccm5_reducedIdeal_comap_open J U
  apply ccm5_reducedIdeal_eq_of_support_eq
  ext b
  simp only [Scheme.IdealSheafData.support_comap]
  exact h b.1 b.2

private theorem ccm5_primeGoodOpen_component_ideal_eq
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ∃ U : X.left.Opens, a.1.underlying ∈ U ∧
      U ≤ cycleComponentSmoothLocusAmbientOpen X z.1 ∧
      (ccm3_inverseIdeal f.left x).comap U.ι =
        (ccm3_primeIdeal X.left z.1).comap U.ι := by
  obtain ⟨U, haU, hU, heq⟩ := ccm5_primeGoodOpen_component_zariski_neighborhood f x a z hz
  letI := CycleClassSmoothChartsProofsPart2.ccm5_inverseIdeal_isReduced f.left x
  have : IsIntegral (ccm3_primeIdeal X.left z.1).subscheme :=
    inferInstanceAs (IsIntegral (cycleComponent X.left z.1))
  exact ⟨U, haU, hU, ccm5_reducedIdeal_comap_eq_of_support_eq _ _ U heq⟩

set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_component_restriction_smooth
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (z : X.left) (U : X.left.Opens)
    (hU : U ≤ cycleComponentSmoothLocusAmbientOpen X z) :
    Smooth (((ccm3_primeIdeal X.left z).comap U.ι).subschemeι ≫ U.ι ≫ X.hom) := by
  let J := ccm3_primeIdeal X.left z
  let k := (J.comapIso U.ι).hom ≫ CategoryTheory.Limits.pullback.snd U.ι J.subschemeι
  have hk : k ≫ J.subschemeι = (J.comap U.ι).subschemeι ≫ U.ι := by
    dsimp only [k]
    rw [Category.assoc, ← CategoryTheory.Limits.pullback.condition,
      ← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
  have : IsOpenImmersion k := by dsimp only [k]; infer_instance
  have hsm : Smooth (k ≫ J.subschemeι ≫ X.hom) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,
      ← Scheme.Hom.preimage_smoothLocus_eq]
    apply top_unique
    intro b _
    change k b ∈ (J.subschemeι ≫ X.hom).smoothLocus
    by_contra hn
    have hb := hU ((J.comap U.ι).subschemeι b).2
    change (U.ι ((J.comap U.ι).subschemeι b)) ∉
      cycleComponentι X.left z ''
        (singularLocusClosed (cycleComponentι X.left z ≫ X.hom) : Set _) at hb
    exact hb ⟨k b, hn, congrArg (fun h => h b) hk⟩
  rw [← Category.assoc, hk] at hsm
  exact hsm

private theorem ccm5_primeGoodOpen_inverse_smooth_neighborhood_alt
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ∃ U : X.left.Opens, a.1.underlying ∈ U ∧
      Smooth (((ccm3_inverseIdeal f.left x).comap U.ι).subschemeι ≫ U.ι ≫ X.hom) := by
  obtain ⟨U, haU, hU, heq⟩ := ccm5_primeGoodOpen_component_ideal_eq f x a z hz
  refine ⟨U, haU, ?_⟩
  rw [heq]
  exact ccm5_component_restriction_smooth X z.1 U hU

set_option backward.isDefEq.respectTransparency false in
theorem CycleClassSmoothChartsProofsPart3.ccm5_primeGoodOpen_inverse_mem_smoothLocus
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1)
    (b : (ccm3_inverseIdeal f.left x).subscheme)
    (hb : (ccm3_inverseIdeal f.left x).subschemeι b = a.1.underlying) :
    b ∈ ((ccm3_inverseIdeal f.left x).subschemeι ≫ X.hom).smoothLocus := by
  obtain ⟨U, haU, hsm⟩ := ccm5_primeGoodOpen_inverse_smooth_neighborhood_alt f x a z hz
  let I := ccm3_inverseIdeal f.left x
  let k := (I.comapIso U.ι).hom ≫ CategoryTheory.Limits.pullback.snd U.ι I.subschemeι
  have hk : k ≫ I.subschemeι = (I.comap U.ι).subschemeι ≫ U.ι := by
    dsimp only [k]
    rw [Category.assoc, ← CategoryTheory.Limits.pullback.condition,
      ← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
  have : IsOpenImmersion k := by dsimp only [k]; infer_instance
  have hkSmooth : Smooth (k ≫ I.subschemeι ≫ X.hom) := by
    rw [← Category.assoc, hk]
    exact hsm
  have hbr : b ∈ Set.range k := by
    dsimp only [k]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr (I.comapIso U.ι).hom.surjective,
      Set.image_univ, AlgebraicGeometry.Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
    change I.subschemeι b ∈ U
    rw [hb]
    exact haU
  obtain ⟨b', rfl⟩ := hbr
  have htop := (k ≫ I.subschemeι ≫ X.hom).smoothLocus_eq_top
  rw [← Scheme.Hom.preimage_smoothLocus_eq] at htop
  exact htop.ge (show b' ∈ (⊤ : ((I.comap U.ι).subscheme).Opens) from trivial)

set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_primeGoodOpen_smooth_source_witness
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ∃ (Y : Scheme) (g : Y ⟶ cycleComponent Z.left x) (b : Y),
      Smooth g ∧ Smooth (g ≫ cycleComponentι Z.left x ≫ Z.hom) ∧
      cycleComponentι Z.left x (g b) = f.left a.1.underlying := by
  obtain ⟨U, haU, hsm⟩ := ccm5_primeGoodOpen_inverse_smooth_neighborhood_alt f x a z hz
  let J := ccm3_primeIdeal Z.left x
  let I := ccm3_inverseIdeal f.left x
  let k := (I.comapIso U.ι).hom ≫ CategoryTheory.Limits.pullback.snd U.ι I.subschemeι
  let r := (J.comapIso f.left).hom ≫ CategoryTheory.Limits.pullback.snd f.left J.subschemeι
  have hk : k ≫ I.subschemeι = (I.comap U.ι).subschemeι ≫ U.ι := by
    dsimp only [k]
    rw [Category.assoc, ← CategoryTheory.Limits.pullback.condition,
      ← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
  have hr : r ≫ J.subschemeι = I.subschemeι ≫ f.left := by
    dsimp only [r]
    rw [Category.assoc, ← CategoryTheory.Limits.pullback.condition,
      ← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
    rfl
  have hkr : (k ≫ r) ≫ J.subschemeι = (I.comap U.ι).subschemeι ≫ U.ι ≫ f.left := by
    rw [Category.assoc, hr, ← Category.assoc k, hk, Category.assoc]
  have haI : a.1.underlying ∈ I.support := by
    change a.1.underlying ∈ ((ccm3_inverseIdeal f.left x).support : Set X.left)
    rw [CycleClassSmoothChartsProofsPart3.ccm5_inverseSupport_eq_component_union]
    exact Set.mem_iUnion.mpr ⟨z, hz⟩
  have har : (⟨a.1.underlying, haU⟩ : U) ∈ Set.range (I.comap U.ι).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    exact haI
  obtain ⟨b, hb⟩ := har
  refine ⟨(I.comap U.ι).subscheme, k ≫ r, b, ?_, ?_, ?_⟩
  · dsimp only [k, r]
    infer_instance
  · change Smooth (((k ≫ r) ≫ J.subschemeι) ≫ Z.hom)
    rw [hkr, Category.assoc, Category.assoc, f.w]
    exact hsm
  · change ((k ≫ r) ≫ J.subschemeι) b = _
    rw [hkr]
    change f.left (U.ι ((I.comap U.ι).subschemeι b)) = _
    rw [hb]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem CycleClassSmoothChartsProofsPart3.ccm5_smoothLocus_comp_of_smooth
    {X Y S : Scheme} (f : X ⟶ Y) (g : Y ⟶ S)
    [Smooth f] [LocallyOfFinitePresentation g]
    (x : X) (hx : f x ∈ g.smoothLocus) :
    x ∈ (f ≫ g).smoothLocus := by
  have hf : x ∈ f.smoothLocus := f.smoothLocus_eq_top.ge (Set.mem_univ x)
  change ((f ≫ g).stalkMap x).hom.FormallySmooth
  rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
  exact hx.comp hf

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
theorem CycleClassSmoothChartsProofsPart3.ccm5_pullback_section_smoothLocus
    {P C D S : Scheme} (f : P ⟶ C) (u : D ⟶ C)
    (h : C ⟶ S) (s : D ⟶ P) (hs : s ≫ f = u)
    [Smooth u] [LocallyOfFinitePresentation h]
    [LocallyOfFinitePresentation f]
    (d : D) (hd : s d ∈ (f ≫ h).smoothLocus) :
    d ∈ (u ≫ h).smoothLocus := by
  let r : D ⟶ pullback f u := pullback.lift s (𝟙 D) (by simpa only [Category.id_comp] using hs)
  have hr : r ≫ pullback.snd f u = 𝟙 D := pullback.lift_snd ..
  have he : pullback.fst f u (r d) = s d := by
    exact congrArg (fun k : D ⟶ P => k d) (pullback.lift_fst s (𝟙 D) _)
  have hm : r d ∈ (pullback.fst f u ≫ f ≫ h).smoothLocus := by
    apply CycleClassSmoothChartsProofsPart3.ccm5_smoothLocus_comp_of_smooth
    rwa [he]
  have hc : pullback.fst f u ≫ f ≫ h = pullback.snd f u ≫ u ≫ h := by
    rw [← Category.assoc, pullback.condition, Category.assoc]
  simp only [hc] at hm
  exact ccm5_smoothLocus_of_section (pullback.snd f u) (u ≫ h) r hr d hm
universe u_ccm5

open TensorProduct in
set_option backward.isDefEq.respectTransparency true in
private theorem ccm5_cotangent_split_after_etale
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (P : Algebra.Extension.{u_ccm5} R S) (Q : Algebra.Extension.{u_ccm5} R T)
    (f : P.Hom Q) [Algebra P.Ring Q.Ring]
    (halg : algebraMap P.Ring Q.Ring = f.toRingHom)
    (hEt : f.toRingHom.FormallyEtale)
    (hker : Function.Bijective ((f.mapKer halg).liftBaseChange Q.Ring))
    [Algebra.FormallySmooth R Q.Ring] [Algebra.FormallySmooth R T] :
    ∃ l, l ∘ₗ P.cotangentComplex.baseChange T = LinearMap.id := by
  let eI : T ⊗[S] P.Cotangent ≃ₗ[T] Q.Cotangent := Algebra.Extension.tensorCotangent (R := R) (S := S) (T := T) (P := P) (Q := Q) f halg hker
  let eD : T ⊗[S] P.CotangentSpace ≃ₗ[T] Q.CotangentSpace := Algebra.Extension.tensorCotangentSpaceOfFormallyEtale (R := R) (S := S) (T := T) (P := P) (Q := Q) f hEt
  obtain ⟨l, hl⟩ := Q.formallySmooth_iff_split_injection.mp inferInstance
  have hc : eD.toLinearMap ∘ₗ P.cotangentComplex.baseChange T =
      Q.cotangentComplex ∘ₗ eI.toLinearMap := by
    ext x
    simp only [eI, eD, Algebra.Extension.tensorCotangent,
      Algebra.Extension.tensorCotangentSpaceOfFormallyEtale,
      AlgebraTensorModule.curry_apply, TensorProduct.curry_apply, LinearMap.coe_comp,
      LinearMap.coe_restrictScalars, Function.comp_apply,
      LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul]
    exact Algebra.Extension.CotangentSpace.map_cotangentComplex f x
  refine ⟨eI.symm.toLinearMap ∘ₗ l ∘ₗ eD.toLinearMap, ?_⟩
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hc,
    ← LinearMap.comp_assoc eI.toLinearMap Q.cotangentComplex l, hl, LinearMap.id_comp]
  apply LinearMap.ext
  intro x
  exact eI.symm_apply_apply x
open TensorProduct in
private theorem ccm5_injective_baseChange_of_split
    {S T K : Type*} [CommRing S] [CommRing T] [CommRing K]
    [Algebra S T] [Algebra S K] [Algebra T K] [IsScalarTower S T K]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    (c : M →ₗ[S] N) (l : T ⊗[S] N →ₗ[T] T ⊗[S] M)
    (hl : l ∘ₗ c.baseChange T = LinearMap.id) :
    Function.Injective (c.baseChange K) := by
  let aM := AlgebraTensorModule.cancelBaseChange S T K K M
  let aN := AlgebraTensorModule.cancelBaseChange S T K K N
  have hi : Function.Injective ((c.baseChange T).baseChange K) := by
    apply Function.LeftInverse.injective (g := l.baseChange K)
    intro x
    have hh := congrArg (fun m : T ⊗[S] M →ₗ[T] T ⊗[S] M => m.baseChange K) hl
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hh
    exact DFunLike.congr_fun hh x
  have hc : aN.toLinearMap ∘ₗ (c.baseChange T).baseChange K ∘ₗ aM.symm.toLinearMap =
      c.baseChange K := by
    ext x
    simp only [AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearEquiv.coe_coe, LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
      aM, aN, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      LinearMap.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  rw [← hc]
  exact aN.injective.comp (hi.comp aM.symm.injective)
open TensorProduct in
set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_formallySmooth_of_cotangent_field
    {R S K : Type*} [CommRing R] [CommRing S] [IsLocalRing S] [Field K]
    [Algebra R S] [Algebra S K]
    (P : Algebra.Extension.{u_ccm5} R S)
    [Algebra.FormallySmooth R P.Ring]
    [Module.Free P.Ring (KaehlerDifferential R P.Ring)]
    [Module.Finite P.Ring (KaehlerDifferential R P.Ring)]
    (hfg : P.ker.FG)
    (hmax : IsLocalRing.maximalIdeal S ≤ RingHom.ker (algebraMap S K))
    (hinj : Function.Injective (P.cotangentComplex.baseChange K)) :
    Algebra.FormallySmooth R S := by
  let f : IsLocalRing.ResidueField S →ₐ[S] K :=
    Ideal.Quotient.liftₐ _ (Algebra.ofId _ _) hmax
  let := f.toAlgebra
  have : IsScalarTower S (IsLocalRing.ResidueField S) K :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  apply (Algebra.FormallySmooth.iff_injective_lTensor_residueField P hfg).mpr
  change Function.Injective (P.cotangentComplex.baseChange (IsLocalRing.ResidueField S))
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective _ K]
  change Function.Injective
    ((P.cotangentComplex.baseChange (IsLocalRing.ResidueField S)).baseChange K)
  let aM := AlgebraTensorModule.cancelBaseChange S (IsLocalRing.ResidueField S) K K P.Cotangent
  let aN := AlgebraTensorModule.cancelBaseChange S (IsLocalRing.ResidueField S) K K P.CotangentSpace
  have hc : aN.toLinearMap ∘ₗ
      (P.cotangentComplex.baseChange (IsLocalRing.ResidueField S)).baseChange K ∘ₗ
      aM.symm.toLinearMap = P.cotangentComplex.baseChange K := by
    ext x
    simp only [AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearEquiv.coe_coe, LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
      aM, aN, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      LinearMap.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  rw [← hc] at hinj
  exact (aN.comp_injective _).mp ((aM.symm.injective_comp _).mp hinj)
theorem CycleClassSmoothChartsProofsPart3.ccm5_formallySmooth_of_etale_presentation
    {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]
    [IsLocalRing S] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra S K] [Algebra T K] [IsScalarTower S T K]
    (P : Algebra.Extension.{u_ccm5} R S) (Q : Algebra.Extension.{u_ccm5} R T)
    (f : P.Hom Q) [Algebra P.Ring Q.Ring]
    (halg : algebraMap P.Ring Q.Ring = f.toRingHom)
    (hEt : f.toRingHom.FormallyEtale)
    (hker : Function.Bijective ((f.mapKer halg).liftBaseChange Q.Ring))
    [Algebra.FormallySmooth R P.Ring] [Algebra.FormallySmooth R Q.Ring]
    [Algebra.FormallySmooth R T]
    [Module.Free P.Ring (KaehlerDifferential R P.Ring)]
    [Module.Finite P.Ring (KaehlerDifferential R P.Ring)]
    (hfg : P.ker.FG)
    (hmax : IsLocalRing.maximalIdeal S ≤ RingHom.ker (algebraMap S K)) :
    Algebra.FormallySmooth R S := by
  obtain ⟨l, hl⟩ := ccm5_cotangent_split_after_etale P Q f halg hEt hker
  apply ccm5_formallySmooth_of_cotangent_field (K := K) P hfg hmax
  exact ccm5_injective_baseChange_of_split (K := K) P.cotangentComplex l hl
set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_extension_kernel_baseChange
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (P : Algebra.Extension.{u_ccm5} R S) (Q : Algebra.Extension.{u_ccm5} R T)
    (f : P.Hom Q) [Algebra P.Ring Q.Ring]
    (halg : algebraMap P.Ring Q.Ring = f.toRingHom)
    [Algebra P.Ring T] [IsScalarTower P.Ring S T] [IsScalarTower P.Ring Q.Ring T]
    [Module.Flat P.Ring Q.Ring]
    (hbase : IsBaseChange Q.Ring (IsScalarTower.toAlgHom P.Ring S T).toLinearMap) :
    Function.Bijective ((f.mapKer halg).liftBaseChange Q.Ring) := by
  apply IsBaseChange.of_left_exact Q.Ring (f.mapKer halg)
    (Algebra.linearMap P.Ring Q.Ring) (IsScalarTower.toAlgHom P.Ring S T).toLinearMap
    (f := P.ker.subtype) (g := Algebra.linearMap P.Ring S)
    (f' := Q.ker.subtype) (g' := Algebra.linearMap Q.Ring T)
  · ext x
    exact congrArg (fun k : P.Ring →+* Q.Ring => k x.1) halg
  · apply LinearMap.ext
    intro x
    exact (IsScalarTower.algebraMap_apply P.Ring S T x).symm.trans
      (IsScalarTower.algebraMap_apply P.Ring Q.Ring T x)
  · exact IsBaseChange.linearMap P.Ring Q.Ring
  · exact hbase
  · exact LinearMap.exact_subtype_ker_map (Algebra.linearMap P.Ring S)
  · exact Subtype.val_injective
  · exact LinearMap.exact_subtype_ker_map (Algebra.linearMap Q.Ring T)
  · exact Subtype.val_injective
set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_formallySmooth_of_local_etale_square
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing S] [IsLocalRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [IsLocalHom (algebraMap S T)]
    (P : Algebra.Extension.{u_ccm5} R S) (Q : Algebra.Extension.{u_ccm5} R T)
    (f : P.Hom Q) [Algebra P.Ring Q.Ring]
    (halg : algebraMap P.Ring Q.Ring = f.toRingHom)
    (hEt : f.toRingHom.FormallyEtale)
    [Algebra P.Ring T] [IsScalarTower P.Ring S T] [IsScalarTower P.Ring Q.Ring T]
    [Module.Flat P.Ring Q.Ring]
    (hbase : IsBaseChange Q.Ring (IsScalarTower.toAlgHom P.Ring S T).toLinearMap)
    [Algebra.FormallySmooth R P.Ring] [Algebra.FormallySmooth R Q.Ring]
    [Algebra.FormallySmooth R T]
    [Module.Free P.Ring (KaehlerDifferential R P.Ring)]
    [Module.Finite P.Ring (KaehlerDifferential R P.Ring)]
    (hfg : P.ker.FG) : Algebra.FormallySmooth R S := by
  let K := IsLocalRing.ResidueField T
  let : Algebra S K := ((algebraMap T K).comp (algebraMap S T)).toAlgebra
  have : IsScalarTower S T K := IsScalarTower.of_algebraMap_eq' rfl
  have hmax : IsLocalRing.maximalIdeal S ≤ RingHom.ker (algebraMap S K) := by
    intro x hx
    change IsLocalRing.residue T (algebraMap S T x) = 0
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    exact IsLocalRing.map_maximalIdeal_le (algebraMap S T)
      (Ideal.mem_map_of_mem (algebraMap S T) hx)
  exact CycleClassSmoothChartsProofsPart3.ccm5_formallySmooth_of_etale_presentation (K := K) P Q f halg hEt
    (ccm5_extension_kernel_baseChange P Q f halg hbase) hfg hmax
open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_primeGoodOpen_etale_smooth_source_witness
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ∃ (D : Scheme) (u : D ⟶ cycleComponent Z.left x) (d : D)
      (hu : Etale u),
      letI := hu
      d ∈ (u ≫ cycleComponentι Z.left x ≫ Z.hom).smoothLocus ∧
      cycleComponentι Z.left x (u d) = f.left a.1.underlying := by
  obtain ⟨W, s, t, hW, w, ht, hst, hw⟩ :=
    ccm5_smooth_etale_local_section_aux X Z f (dim Z.left) a.1
  let := ht
  let J := ccm3_primeIdeal Z.left x
  let I := ccm3_inverseIdeal f.left x
  have haI : a.1.underlying ∈ I.support := by
    change a.1.underlying ∈ ((ccm3_inverseIdeal f.left x).support : Set X.left)
    rw [CycleClassSmoothChartsProofsPart3.ccm5_inverseSupport_eq_component_union]
    exact Set.mem_iUnion.mpr ⟨z, hz⟩
  obtain ⟨b, hb⟩ := I.range_subschemeι.ge haI
  let e := J.comapIso f.left
  let p := e.hom b
  have hp : pullback.fst f.left J.subschemeι p = a.1.underlying := by
    change (e.hom ≫ pullback.fst f.left J.subschemeι) b = _
    rw [Scheme.IdealSheafData.comapIso_hom_fst]
    exact hb
  have hs : s.left ≫ f.left = t.left := congrArg Over.Hom.left hst
  have hw' : s.left w.underlying = a.1.underlying := by
    exact congrArg Point.underlying hw
  have hwC : t.left w.underlying =
      J.subschemeι (pullback.snd f.left J.subschemeι p) := by
    rw [← hs]
    change f.left (s.left w.underlying) = _
    rw [hw', ← hp]
    exact congrArg (fun k => k p) (pullback.condition (f := f.left) (g := J.subschemeι))
  obtain ⟨d, hdw, hdc⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := t.left) (g := J.subschemeι) w.underlying
    (pullback.snd f.left J.subschemeι p) hwC
  let v : pullback t.left J.subschemeι ⟶ pullback f.left J.subschemeι :=
    pullback.lift (pullback.fst t.left J.subschemeι ≫ s.left)
      (pullback.snd t.left J.subschemeι) (by
        rw [Category.assoc, hs, pullback.condition])
  have hv : v ≫ pullback.snd f.left J.subschemeι =
      pullback.snd t.left J.subschemeι := pullback.lift_snd ..
  have hvd : v d = p := by
    apply (pullback.fst f.left J.subschemeι).isClosedEmbedding.injective
    change (v ≫ pullback.fst f.left J.subschemeι) d = _
    rw [pullback.lift_fst]
    change s.left (pullback.fst t.left J.subschemeι d) = _
    rw [hdw, hw', hp]
  have hbsm := (CycleClassSmoothChartsProofsPart3.ccm5_primeGoodOpen_inverse_mem_smoothLocus) f x a z hz b hb
  have hec : e.inv ≫ I.subschemeι = pullback.fst f.left J.subschemeι := by
    exact Scheme.IdealSheafData.comapIso_inv_subschemeι J f.left
  have hepb : e.inv p = b := by
    change (e.hom ≫ e.inv) b = b
    rw [e.hom_inv_id]
    rfl
  have hm := (CycleClassSmoothChartsProofsPart3.ccm5_smoothLocus_comp_of_smooth) e.inv
    (I.subschemeι ≫ X.hom) p (by rw [hepb]; exact hbsm)
  have hec' : e.inv ≫ I.subschemeι ≫ X.hom =
      pullback.snd f.left J.subschemeι ≫ J.subschemeι ≫ Z.hom := by
    rw [← Category.assoc, hec, ← f.w, ← Category.assoc,
      pullback.condition, Category.assoc]
  simp only [hec'] at hm
  have hdsm := (CycleClassSmoothChartsProofsPart3.ccm5_pullback_section_smoothLocus)
    (pullback.snd f.left J.subschemeι) (pullback.snd t.left J.subschemeι)
    (J.subschemeι ≫ Z.hom) v hv d (hvd.symm ▸ hm)
  refine ⟨pullback t.left J.subschemeι, pullback.snd t.left J.subschemeι,
    d, inferInstance, hdsm, ?_⟩
  change J.subschemeι (pullback.snd t.left J.subschemeι d) = _
  rw [hdc, ← hwC, ← hs]
  change f.left (s.left w.underlying) = _
  rw [hw']
open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
theorem CycleClassSmoothChartsProofsPart3.ccm5_closed_pullback_stalk_square
    {W Z C : Scheme} (t : W ⟶ Z) (i : C ⟶ Z) [IsClosedImmersion i]
    (d : (pullback t i : Scheme)) :
    let e := Z.presheaf.stalkCongr (Inseparable.of_eq
      (congrArg (fun k : pullback t i ⟶ Z => k d) (pullback.condition (f := t) (g := i))))
    t.stalkMap (pullback.fst t i d) ≫ (pullback.fst t i).stalkMap d =
      e.hom ≫ i.stalkMap (pullback.snd t i d) ≫ (pullback.snd t i).stalkMap d := by
  dsimp only
  rw [← Scheme.Hom.stalkMap_comp, ← Scheme.Hom.stalkMap_comp]
  exact Scheme.Hom.stalkMap_congr_hom _ _ (pullback.condition (f := t) (g := i)) d

private theorem ccm5_factor_fromSpecStalk_at_closedPoint
    {X : Scheme} (R : CommRingCat) [IsLocalRing R]
    (k : Spec R ⟶ X) (x : X) (hx : k (IsLocalRing.closedPoint R) = x) :
    ∃ r : X.presheaf.stalk x ⟶ R,
      Spec.map r ≫ X.fromSpecStalk x = k := by
  subst x
  exact ⟨Scheme.stalkClosedPointTo k, Scheme.Spec_stalkClosedPointTo_fromSpecStalk k⟩

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
theorem CycleClassSmoothChartsProofsPart3.ccm5_closed_pullback_stalk_kernel
    {W Z C : Scheme} (t : W ⟶ Z) (i : C ⟶ Z) [IsClosedImmersion i]
    (d : (pullback t i : Scheme)) :
    let e := Z.presheaf.stalkCongr (Inseparable.of_eq
      (congrArg (fun k : pullback t i ⟶ Z => k d) (pullback.condition (f := t) (g := i))))
    RingHom.ker ((pullback.fst t i).stalkMap d).hom =
      (RingHom.ker (e.hom ≫ i.stalkMap (pullback.snd t i d)).hom).map
        (t.stalkMap (pullback.fst t i d)).hom := by
  let w := pullback.fst t i d
  let c := pullback.snd t i d
  let e := Z.presheaf.stalkCongr (Inseparable.of_eq
    (congrArg (fun k : pullback t i ⟶ Z => k d) (pullback.condition (f := t) (g := i))))
  let f := t.stalkMap w
  let p := e.hom ≫ i.stalkMap c
  let q := (pullback.fst t i).stalkMap d
  let g := (pullback.snd t i).stalkMap d
  have hcomm : f ≫ q = p ≫ g := CycleClassSmoothChartsProofsPart3.ccm5_closed_pullback_stalk_square t i d
  let J := (RingHom.ker p.hom).map f.hom
  have hle : J ≤ RingHom.ker q.hom := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    change RingHom.ker p.hom ≤ RingHom.ker (f ≫ q).hom
    rw [hcomm]
    intro a ha
    change g.hom (p.hom a) = 0
    rw [ha, map_zero]
  let D := (W.presheaf.stalk w) ⧸ J
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top q.hom) hle
  letI : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hJ
  letI : IsLocalRing D := IsLocalRing.of_surjective' (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective
  let v : W.presheaf.stalk w ⟶ CommRingCat.of D := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have : IsLocalHom v.hom := IsLocalHom.of_surjective v.hom Ideal.Quotient.mk_surjective
  have hp : Function.Surjective p.hom :=
    (i.stalkMap_surjective c).comp (ConcreteCategory.bijective_of_isIso e.hom).2
  have hpv : RingHom.ker p.hom ≤ RingHom.ker (f ≫ v).hom := by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f.hom ha)
  let l : C.presheaf.stalk c ⟶ CommRingCat.of D :=
    CommRingCat.ofHom (p.hom.liftOfSurjective hp ⟨(f ≫ v).hom, hpv⟩)
  have hpl : p ≫ l = f ≫ v := by
    exact CommRingCat.hom_ext (RingHom.liftOfSurjective_comp p.hom hp _)
  let kw := Spec.map v ≫ W.fromSpecStalk w
  let kc := Spec.map l ≫ C.fromSpecStalk c
  have hcone : kw ≫ t = kc ≫ i := by
    dsimp only [kw, kc]
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc]
    have he : Spec.map e.hom ≫ Z.fromSpecStalk (t w) = Z.fromSpecStalk (i c) :=
      by
        dsimp only [e, TopCat.Presheaf.stalkCongr]
        exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
    change Spec.map (f ≫ v) ≫ Z.fromSpecStalk (t w) = _
    rw [← hpl]
    dsimp only [p]
    rw [Category.assoc, Spec.map_comp, Category.assoc, he]
  let k := pullback.lift kw kc hcone
  have hkd : k (IsLocalRing.closedPoint (CommRingCat.of D)) = d := by
    apply (pullback.fst t i).isClosedEmbedding.injective
    change (k ≫ pullback.fst t i) _ = w
    rw [pullback.lift_fst]
    change W.fromSpecStalk w (Spec.map v (IsLocalRing.closedPoint (CommRingCat.of D))) = w
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨r, hr⟩ := ccm5_factor_fromSpecStalk_at_closedPoint (CommRingCat.of D) k d hkd
  have hqr : q ≫ r = v := by
    apply Spec.map_injective
    apply (cancel_mono (W.fromSpecStalk w)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, hr]
    exact pullback.lift_fst ..
  apply le_antisymm _ hle
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change v.hom a = 0
  rw [← hqr]
  change r.hom (q.hom a) = 0
  rw [ha, map_zero]

end HodgeLean.Adapters
