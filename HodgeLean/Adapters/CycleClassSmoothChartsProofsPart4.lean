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
public import HodgeLean.Adapters.CycleClassSmoothChartsProofsPart3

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

-- Match the Ext universe of the rational support comparison.
set_option quotPrecheck false in
local notation "TopCat.Sheaf.supportH" => TopCat.Sheaf.supportH.{0, 0}

attribute [local instance] overSpecAlgebra

local instance ccm5_relHGroupPart4 (T : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat T)
    (U V : Opens T) (f : U ⟶ V) (n : ℕ) :
    AddCommGroup (CategoryTheory.Sheaf.relH F n f) :=
  CategoryTheory.Abelian.Ext.instAddCommGroup

universe u_ccm5

open TensorProduct in
set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_extension_kernel_baseChange_of_map
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (P : Algebra.Extension.{u_ccm5} R S) (Q : Algebra.Extension.{u_ccm5} R T)
    (f : P.Hom Q) [Algebra P.Ring Q.Ring]
    (halg : algebraMap P.Ring Q.Ring = f.toRingHom)
    [Module.Flat P.Ring Q.Ring]
    (hmap : Q.ker = P.ker.map f.toRingHom) :
    Function.Bijective ((f.mapKer halg).liftBaseChange Q.Ring) := by
  let l := (f.mapKer halg).liftBaseChange Q.Ring
  let c := Q.ker.subtype ∘ₗ l
  have hc : c = (AlgebraTensorModule.rid P.Ring Q.Ring Q.Ring).toLinearMap ∘ₗ
      P.ker.subtype.baseChange Q.Ring := by
    ext a
    simp only [AlgebraTensorModule.curry_apply, TensorProduct.curry_apply, LinearMap.coe_restrictScalars, c, l, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.liftBaseChange_tmul, one_smul, Submodule.subtype_apply,
      LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
      AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one, halg]
    rfl
  constructor
  · apply Function.Injective.of_comp (f := Q.ker.subtype)
    change Function.Injective c
    rw [hc]
    exact (AlgebraTensorModule.rid P.Ring Q.Ring Q.Ring).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap P.ker.subtype
        Subtype.val_injective)
  · have hr : LinearMap.range c = Q.ker := by
      dsimp only [c, l]
      rw [LinearMap.comp_liftBaseChange, LinearMap.range_liftBaseChange]
      conv_rhs => rw [hmap]
      congr 1
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a.1, a.2, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
    intro y
    obtain ⟨a, ha⟩ := hr.ge y.2
    exact ⟨a, Subtype.ext ha⟩

set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_formallySmooth_of_local_etale_kernel
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing S] [IsLocalRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [IsLocalHom (algebraMap S T)]
    (P : Algebra.Extension.{u_ccm5} R S) (Q : Algebra.Extension.{u_ccm5} R T)
    (f : P.Hom Q) [Algebra P.Ring Q.Ring]
    (halg : algebraMap P.Ring Q.Ring = f.toRingHom)
    (hEt : f.toRingHom.FormallyEtale)
    [Module.Flat P.Ring Q.Ring]
    (hmap : Q.ker = P.ker.map f.toRingHom)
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
    (ccm5_extension_kernel_baseChange_of_map P Q f halg hmap) hfg hmax


open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_smoothLocus_descend_closed_etale
    {W Z C B₀ : Scheme} (t : W ⟶ Z) (i : C ⟶ Z) (h : Z ⟶ B₀)
    [IsLocallyNoetherian Z] [IsClosedImmersion i] [Etale t] [Smooth h]
    (d : (pullback t i : Scheme))
    (hd : d ∈ (pullback.fst t i ≫ t ≫ h).smoothLocus) :
    pullback.snd t i d ∈ (i ≫ h).smoothLocus := by
  let w := pullback.fst t i d
  let c := pullback.snd t i d
  have he : t w = i c := congrArg (fun k : pullback t i ⟶ Z => k d)
    (pullback.condition (f := t) (g := i))
  let e := Z.presheaf.stalkCongr (Inseparable.of_eq he)
  let eR := B₀.presheaf.stalkCongr (Inseparable.of_eq (congrArg h he))
  let R := B₀.presheaf.stalk (h (t w))
  let A := Z.presheaf.stalk (t w)
  let B := W.presheaf.stalk w
  let S := C.presheaf.stalk c
  let T := (pullback t i).presheaf.stalk d
  let a : R ⟶ A := h.stalkMap (t w)
  let f : A ⟶ B := t.stalkMap w
  let p : A ⟶ S := e.hom ≫ i.stalkMap c
  let q : B ⟶ T := (pullback.fst t i).stalkMap d
  let g : S ⟶ T := (pullback.snd t i).stalkMap d
  have hcomm : f ≫ q = p ≫ g := CycleClassSmoothChartsProofsPart3.ccm5_closed_pullback_stalk_square t i d
  letI : Algebra R A := a.hom.toAlgebra
  letI : Algebra A B := f.hom.toAlgebra
  letI : Algebra A S := p.hom.toAlgebra
  letI : Algebra B T := q.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  letI : Algebra R B := (a ≫ f).hom.toAlgebra
  letI : Algebra R S := (a ≫ p).hom.toAlgebra
  letI : Algebra R T := (a ≫ f ≫ q).hom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' (by
    change (a ≫ f ≫ q).hom = (a ≫ p ≫ g).hom
    rw [← hcomm])
  have : IsLocalHom (algebraMap S T) := inferInstanceAs (IsLocalHom g.hom)
  have hA : a.hom.FormallySmooth := by
    change t w ∈ h.smoothLocus
    rw [h.smoothLocus_eq_top]
    trivial
  have hB : (a ≫ f).hom.FormallySmooth := by
    change (h.stalkMap (t w) ≫ t.stalkMap w).hom.FormallySmooth
    rw [← Scheme.Hom.stalkMap_comp]
    change w ∈ (t ≫ h).smoothLocus
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  have hT : (a ≫ f ≫ q).hom.FormallySmooth := by
    change (h.stalkMap (t w) ≫ t.stalkMap w ≫ (pullback.fst t i).stalkMap d).hom.FormallySmooth
    change ((pullback.fst t i ≫ t ≫ h).stalkMap d).hom.FormallySmooth at hd
    simpa only [Scheme.Hom.stalkMap_comp, Category.assoc] using hd
  have : Algebra.FormallySmooth R A := hA
  have : Algebra.FormallySmooth R B := hB
  have : Algebra.FormallySmooth R T := hT
  have : Algebra.EssFiniteType R A := LocallyOfFiniteType.stalkMap h (t w)
  have : Module.Finite A (KaehlerDifferential R A) := inferInstance
  have : Module.Free A (KaehlerDifferential R A) := Module.free_of_flat_of_isLocalRing
  have : Module.Flat A B := Flat.stalkMap t w
  letI P : Algebra.Extension R S := Algebra.Extension.ofSurjective
    (IsScalarTower.toAlgHom R A S)
    ((i.stalkMap_surjective c).comp (ConcreteCategory.bijective_of_isIso e.hom).2)
  letI Q : Algebra.Extension R T := Algebra.Extension.ofSurjective
    (IsScalarTower.toAlgHom R B T) ((pullback.fst t i).stalkMap_surjective d)
  let F : P.Hom Q :=
    { toRingHom := f.hom
      toRingHom_algebraMap := fun _ => rfl
      algebraMap_toRingHom := fun x => congrArg (fun k : A ⟶ T => k.hom x) hcomm }
  have hEt : f.hom.FormallyEtale := by
    have hfs : f.hom.FormallySmooth := by
      change w ∈ t.smoothLocus
      rw [t.smoothLocus_eq_top]
      trivial
    have : Algebra.FormallySmooth A B := hfs
    have : Algebra.FormallyUnramified A B := FormallyUnramified.stalkMap t w
    exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
  letI : Algebra P.Ring Q.Ring := F.toRingHom.toAlgebra
  have : Module.Flat P.Ring Q.Ring := inferInstanceAs (Module.Flat A B)
  have : Algebra.FormallySmooth R P.Ring := inferInstanceAs (Algebra.FormallySmooth R A)
  have : Algebra.FormallySmooth R Q.Ring := inferInstanceAs (Algebra.FormallySmooth R B)
  have : Module.Free P.Ring (KaehlerDifferential R P.Ring) :=
    inferInstanceAs (Module.Free A (KaehlerDifferential R A))
  have : Module.Finite P.Ring (KaehlerDifferential R P.Ring) :=
    inferInstanceAs (Module.Finite A (KaehlerDifferential R A))
  have hmap : Q.ker = P.ker.map F.toRingHom := CycleClassSmoothChartsProofsPart3.ccm5_closed_pullback_stalk_kernel t i d
  have hfg : P.ker.FG := (isNoetherianRing_iff_ideal_fg A).mp inferInstance P.ker
  have hS : Algebra.FormallySmooth R S := ccm5_formallySmooth_of_local_etale_kernel
    P Q F rfl hEt hmap hfg
  have hap : a ≫ p = eR.hom ≫ (i ≫ h).stalkMap c := by
    dsimp only [a, p]
    rw [← Category.assoc, h.stalkMap_congr_point (t w) (i c) he,
      Category.assoc, ← Scheme.Hom.stalkMap_comp]
  have hs : (a ≫ p).hom.FormallySmooth := hS
  rw [hap] at hs
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
    eR.hom ((i ≫ h).stalkMap c)).mp hs

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_primeGoodOpen_etale_slice_witness
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ∃ (W : Over (Spec ↧ℂ)) (t : W ⟶ Z)
      (d : (pullback t.left (cycleComponentι Z.left x) : Scheme))
      (ht : Etale t.left),
      letI := ht
      d ∈ (pullback.snd t.left (cycleComponentι Z.left x) ≫
        cycleComponentι Z.left x ≫ Z.hom).smoothLocus ∧
      cycleComponentι Z.left x (pullback.snd t.left (cycleComponentι Z.left x) d) =
        f.left a.1.underlying := by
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
  refine ⟨W, t, d, ht, hdsm, ?_⟩
  change J.subschemeι (pullback.snd t.left J.subschemeι d) = _
  rw [hdc, ← hwC, ← hs]
  change f.left (s.left w.underlying) = _
  rw [hw']

private theorem ccm5_component_image_mem_smoothSupport_of_stalk
    (Z : Over (Spec ↧ℂ))
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (x : Z.left) (b : cycleComponent Z.left x) (a : ComplexPoint Z)
    (hb : cycleComponentι Z.left x b = a.underlying)
    (hsm : ((cycleComponentι Z.left x ≫ Z.hom).stalkMap b).hom.FormallySmooth) :
    a ∈ cycleComponentSmoothSupportAmbientOpen Z x := by
  change a.underlying ∉ cycleComponentι Z.left x ''
    (singularLocusClosed (cycleComponentι Z.left x ≫ Z.hom) : Set _)
  rintro ⟨c, hc, he⟩
  have hcb : c = b := (cycleComponentι Z.left x).isClosedEmbedding.injective
    (he.trans hb.symm)
  subst c
  exact hc hsm

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_primeGoodOpen_image_mem_smoothSupport
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) (x : Z.left)
    (hx : Order.coheight x = q) (a : ccm5_primeGoodOpen f x)
    (haS : a.1 ∈ (ccm4_inverseAnalyticSupport f
      (cycleComponentAnalyticClosedSupport Z x) : Set (ComplexPoint X))) :
    Point.map f a.1 ∈ cycleComponentSmoothSupportAmbientOpen Z x := by
  rw [ccm5_inverseAnalyticSupport_eq_component_union_aux] at haS
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp haS
  obtain ⟨W, t, d, ht, hd, he⟩ := ccm5_primeGoodOpen_etale_slice_witness f x a z hz
  letI := ht
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have hsm := ccm5_smoothLocus_descend_closed_etale t.left
    (cycleComponentι Z.left x) Z.hom d (by
      simpa only [← Category.assoc, pullback.condition] using hd)
  exact ccm5_component_image_mem_smoothSupport_of_stalk Z x
    (pullback.snd t.left (cycleComponentι Z.left x) d) (Point.map f a.1) he hsm

private theorem ccm5_reduced_closedImmersion_iso_of_range_eq
    {Y₁ Y₂ T : Scheme} (i₁ : Y₁ ⟶ T) (i₂ : Y₂ ⟶ T)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    [IsReduced Y₁] [IsReduced Y₂] (h : Set.range i₁ = Set.range i₂) :
    ∃ e : Y₁ ≅ Y₂, e.hom ≫ i₂ = i₁ := by
  have hk (Y : Scheme) [IsReduced Y] (i : Y ⟶ T) :
      i.ker = Scheme.IdealSheafData.vanishingIdeal (.closure (Set.range i)) := by
    have hi := Scheme.IdealSheafData.map_vanishingIdeal i (⊤ : Closeds Y)
    simpa only [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
      Scheme.IdealSheafData.map_bot, Closeds.coe_top, Set.image_univ] using hi
  have he : i₂.ker = i₁.ker := by rw [hk Y₂ i₂, hk Y₁ i₁, h]
  let e := IsClosedImmersion.lift i₂ i₁ he.le
  have : IsIso e := IsClosedImmersion.isIso_lift i₂ i₁ he
  exact ⟨asIso e, IsClosedImmersion.lift_fac i₂ i₁ he.le⟩

private theorem ccm5_range_morphismRestrict {Y T : Scheme} (i : Y ⟶ T) (U : T.Opens) :
    Set.range (i ∣_ U) = U.ι ⁻¹' Set.range i := by
  ext b
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.1, (morphismRestrict_base_coe i U c).symm⟩
  · rintro ⟨c, hc⟩
    have hcU : c ∈ i ⁻¹ᵁ U := by
      change i c ∈ U
      exact hc ▸ b.2
    refine ⟨⟨c, hcU⟩, Subtype.ext ?_⟩
    exact (morphismRestrict_base_coe i U ⟨c, hcU⟩).trans hc

private theorem ccm5_inverseIdeal_support_eq_component_union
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
  change a ∈ (I.support : Set X.left) ↔ _
  rw [← I.range_subschemeι, hrange]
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


private theorem ccm5_primeGoodOpen_algebraic_component_neighborhood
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
      have hn' : a.1.underlying ∉ closure ({w.1} : Set X.left) := hn hz
      have hn'' : ∀ᶠ b in 𝓝 a.1.underlying, b ∉ closure ({w.1} : Set X.left) :=
        isClosed_closure.isOpen_compl.mem_nhds hn'
      exact hn''.mono (fun _ hb _ => hb)
  have hs : a.1.underlying ∈ cycleComponentSmoothLocusAmbientOpen X z.1 := by
    have h := CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_mem_smoothSupport f x a
      ((ccm5_primeEnumeration f x).symm z)
    simp only [Equiv.apply_symm_apply] at h
    change a.1.underlying ∉ cycleComponentSingularAmbientClosedFiltration X z.1 0
    exact h
  have hgood : ∀ᶠ b in 𝓝 a.1.underlying,
      b ∈ cycleComponentSmoothLocusAmbientOpen X z.1 :=
    (cycleComponentSmoothLocusAmbientOpen X z.1).isOpen.mem_nhds hs
  obtain ⟨U, hU, hopen, haU⟩ := mem_nhds_iff.mp (hgood.and hothers)
  refine ⟨⟨U, hopen⟩, haU, fun b hb => (hU hb).1, fun b hb => ?_⟩
  change b ∈ ((ccm3_inverseIdeal f.left x).support : Set X.left) ↔ _
  rw [ccm5_inverseIdeal_support_eq_component_union]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp h
    by_cases he : w = z
    · subst w
      exact hw
    · exact ((hU hb).2 w he hw).elim
  · intro hz'
    exact Set.mem_iUnion.mpr ⟨z, hz'⟩

private theorem ccm5_primeGoodOpen_inverse_smooth_neighborhood
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ∃ U : X.left.Opens, a.1.underlying ∈ U ∧
      Smooth (((ccm3_inverseIdeal f.left x).subschemeι ⁻¹ᵁ U).ι ≫
        (ccm3_inverseIdeal f.left x).subschemeι ≫ X.hom) := by
  obtain ⟨U, haU, hUs, heq⟩ :=
    ccm5_primeGoodOpen_algebraic_component_neighborhood f x a z hz
  let i := cycleComponentι X.left z.1
  let j := (ccm3_inverseIdeal f.left x).subschemeι
  have hpre : i ⁻¹ᵁ U ≤ (i ≫ X.hom).smoothLocus := by
    intro b hb
    have h := hUs hb
    change i b ∉ i '' (singularLocusClosed (i ≫ X.hom) : Set _) at h
    by_contra hn
    exact h ⟨b, hn, rfl⟩
  have hsm : Smooth ((i ⁻¹ᵁ U).ι ≫ i ≫ X.hom) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    apply top_unique
    intro b _
    exact hpre b.2
  have : IsReduced (ccm3_inverseIdeal f.left x).subscheme :=
    CycleClassSmoothChartsProofsPart2.ccm5_inverseIdeal_isReduced f.left x
  have hr : Set.range (j ∣_ U) = Set.range (i ∣_ U) := by
    rw [ccm5_range_morphismRestrict, ccm5_range_morphismRestrict]
    rw [show Set.range j = ((ccm3_inverseIdeal f.left x).support : Set X.left) from
      (ccm3_inverseIdeal f.left x).range_subschemeι, range_cycleComponentι]
    ext b
    exact heq b.1 b.2
  obtain ⟨e, he⟩ := ccm5_reduced_closedImmersion_iso_of_range_eq (j ∣_ U) (i ∣_ U) hr
  refine ⟨U, haU, ?_⟩
  have hcomp : e.hom ≫ (i ⁻¹ᵁ U).ι ≫ i ≫ X.hom =
      (j ⁻¹ᵁ U).ι ≫ j ≫ X.hom := by
    rw [← morphismRestrict_ι_assoc, ← Category.assoc e.hom, he,
      morphismRestrict_ι_assoc]
  rw [← hcomp]
  infer_instance

private theorem ccm5_inverseIdeal_projection_smooth
    {X Z : Scheme} (f : X ⟶ Z) [Smooth f] (x : Z) :
    Smooth (Scheme.IdealSheafData.subschemeMap (ccm3_inverseIdeal f x)
      (ccm3_primeIdeal Z x) f ((ccm3_primeIdeal Z x).le_map_comap f)) := by
  change Smooth (((ccm3_primeIdeal Z x).comap f).subschemeMap
    (ccm3_primeIdeal Z x) f ((ccm3_primeIdeal Z x).le_map_comap f))
  rw [← Scheme.IdealSheafData.comapIso_hom_snd]
  infer_instance

private theorem ccm5_primeGoodOpen_smooth_cover_of_component_point
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (x : Z.left) (a : ccm5_primeGoodOpen f x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ∃ (W : Scheme) (p : W ⟶ cycleComponent Z.left x) (w : W),
      Smooth p ∧ Smooth (p ≫ cycleComponentι Z.left x ≫ Z.hom) ∧
      cycleComponentι Z.left x (p w) = (Point.map f a.1).underlying := by
  obtain ⟨U, haU, hsm⟩ := ccm5_primeGoodOpen_inverse_smooth_neighborhood f x a z hz
  let I := ccm3_inverseIdeal f.left x
  let J := ccm3_primeIdeal Z.left x
  let k := Scheme.IdealSheafData.subschemeMap I J f.left (J.le_map_comap f.left)
  have hk : k ≫ J.subschemeι = I.subschemeι ≫ f.left :=
    Scheme.IdealSheafData.subschemeMap_subschemeι I J f.left (J.le_map_comap f.left)
  have hs : a.1.underlying ∈ I.support := by
    change a.1.underlying ∈ ((ccm3_inverseIdeal f.left x).support : Set X.left)
    rw [ccm5_inverseIdeal_support_eq_component_union]
    exact Set.mem_iUnion.mpr ⟨z, hz⟩
  obtain ⟨b, hb⟩ := I.range_subschemeι.symm.subset hs
  have hbU : b ∈ I.subschemeι ⁻¹ᵁ U := by
    change I.subschemeι b ∈ U
    rwa [hb]
  let V := I.subschemeι ⁻¹ᵁ U
  have : Smooth k := ccm5_inverseIdeal_projection_smooth f.left x
  refine ⟨V.toScheme, V.ι ≫ k, ⟨b, hbU⟩, ?_, ?_, ?_⟩
  · change Smooth (V.ι ≫ k)
    exact smooth_comp V.ι k
  · change Smooth (V.ι ≫ k ≫ J.subschemeι ≫ Z.hom)
    rw [← Category.assoc k, hk, Category.assoc, f.w]
    exact hsm
  · change J.subschemeι ((V.ι ≫ k) ⟨b, hbU⟩) = f.left a.1.underlying
    change (k ≫ J.subschemeι) b = f.left a.1.underlying
    rw [hk, Scheme.Hom.comp_apply, hb]

private theorem ccm5_formallySmooth_of_algebra_retract
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FormallySmooth R B]
    (i : A →ₐ[R] B) (r : B →ₐ[R] A) (h : r.comp i = AlgHom.id R A) :
    Algebra.FormallySmooth R A := by
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI f => ?_
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective R B I hI (f.comp r)
  refine ⟨g.comp i, ?_⟩
  rw [← AlgHom.comp_assoc, hg, AlgHom.comp_assoc, h, AlgHom.comp_id]

private theorem ccm5_formallySmooth_of_ring_retract
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (i : A →+* B) (r : B →+* A)
    (h : r.comp i = RingHom.id A) (hs : (i.comp f).FormallySmooth) :
    f.FormallySmooth := by
  algebraize [f, i.comp f]
  let i' : A →ₐ[R] B := ⟨i, fun _ => rfl⟩
  let r' : B →ₐ[R] A := ⟨r, fun x => congr($h (f x))⟩
  exact ccm5_formallySmooth_of_algebra_retract i' r' (AlgHom.ext fun x => congr($h x))

set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_smooth_of_section
    {W Y Z : Scheme.{0}} (p : W ⟶ Y) (s : Y ⟶ W) (g : Y ⟶ Z)
    (hsp : s ≫ p = 𝟙 Y) [LocallyOfFinitePresentation g] [Smooth (p ≫ g)] :
    Smooth g := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  apply top_unique
  intro y _
  have hy : p (s y) = y := congr($(hsp) y)
  let e := Y.presheaf.stalkCongr (Inseparable.of_eq hy)
  let e' := Z.presheaf.stalkCongr (Inseparable.of_eq (congrArg g hy))
  let i := e.inv ≫ p.stalkMap (s y)
  have hret : i ≫ s.stalkMap y = 𝟙 _ := by
    dsimp only [i]
    rw [Category.assoc, ← Scheme.Hom.stalkMap_comp,
      Scheme.Hom.stalkMap_congr_hom _ _ hsp, Scheme.Hom.stalkMap_id]
    change e.inv ≫ e.hom ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, e.inv_hom_id]
  have hcomm : g.stalkMap y ≫ i = e'.inv ≫ (p ≫ g).stalkMap (s y) := by
    dsimp only [i]
    rw [Scheme.Hom.stalkMap_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc]
    symm
    apply (Iso.inv_comp_eq e').mpr
    exact Scheme.Hom.stalkMap_congr_point g _ _ hy
  have hs : ((p ≫ g).stalkMap (s y)).hom.FormallySmooth := by
    apply (Scheme.Hom.mem_smoothLocus).mp
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  apply (Scheme.Hom.mem_smoothLocus).mpr
  apply ccm5_formallySmooth_of_ring_retract (g.stalkMap y).hom i.hom (s.stalkMap y).hom
  · exact congrArg CommRingCat.Hom.hom hret
  · rw [← CommRingCat.hom_comp, hcomm, CommRingCat.hom_comp]
    exact (RingHom.FormallySmooth.of_bijective
      (ConcreteCategory.bijective_of_isIso e'.inv)).comp hs

private theorem ccm5_smooth_cover_stalk_maps
    {W Y Z : Scheme.{0}} (p : W ⟶ Y) (g : Y ⟶ Z)
    [Smooth p] [Smooth (p ≫ g)] (w : W) :
    (p.stalkMap w).hom.FaithfullyFlat ∧
      (p.stalkMap w).hom.FormallySmooth ∧
      ((p.stalkMap w).hom.comp (g.stalkMap (p w)).hom).FormallySmooth := by
  have hs {V T : Scheme.{0}} (f : V ⟶ T) [Smooth f] (v : V) :
      (f.stalkMap v).hom.FormallySmooth := by
    apply Scheme.Hom.mem_smoothLocus.mp
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  refine ⟨?_, hs p w, ?_⟩
  · algebraize [(p.stalkMap w).hom]
    exact @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap p w) (p.toLRSHom.prop w)
  · rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    exact hs (p ≫ g) w

set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_supportedPullback_germ_normalChart
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (S : Closeds (ComplexPoint Z)) (q : ℕ)
    (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph (ComplexPoint X) (E × (Fin q → ℂ)))
    (d : OpenPartialHomeomorph (ComplexPoint Z) (F × (Fin q → ℂ)))
    (he : ∀ y ∈ e.source, y ∈ (ccm4_inverseAnalyticSupport f S : Set (ComplexPoint X)) ↔ (e y).2 = 0)
    (hd : ∀ y ∈ d.source, y ∈ (S : Set (ComplexPoint Z)) ↔ (d y).2 = 0)
    (V : Opens (ComplexPoint X)) (W : Opens (ComplexPoint Z))
    (hV : (V : Set (ComplexPoint X)) ⊆ e.source)
    (hW : (W : Set (ComplexPoint Z)) ⊆ d.source)
    (hf : ∀ y ∈ V, Point.map f y ∈ W)
    (hn : ∀ y ∈ V, (d (Point.map f y)).2 = (e y).2)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint Z)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Z))).obj
        (AddCommGrpCat.of ℚ)) (2 * q))
    (hu : relativeCohomologyMap ℚ (2 * q)
      (neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint Z)))
        (S : Set (ComplexPoint Z))) (supportedSingularClass Z S (2 * q) u) =
      chartNormalProjectionCoclass F q d (S : Set (ComplexPoint Z)) hd W hW)
    (a : ComplexPoint X) (ha : a ∈ V) :
    ccm5_supportGerm X (ccm4_inverseAnalyticSupport f S) (2 * q) a
      (ccm4_supportedPullback f S (2 * q) u) =
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (ccm4_inverseAnalyticSupport f S : Set (ComplexPoint X)) (2 * q) V a ha
      (chartNormalProjectionCoclass E q e
        (ccm4_inverseAnalyticSupport f S : Set (ComplexPoint X)) he V hV) := by
  let φ : neighborhoodSupportComplementPair (V : Set (ComplexPoint X))
      (ccm4_inverseAnalyticSupport f S : Set (ComplexPoint X)) ⟶
      neighborhoodSupportComplementPair (W : Set (ComplexPoint Z)) (S : Set (ComplexPoint Z)) :=
    TopPair.ofHom
      (TopCat.ofHom ⟨fun y => ⟨Point.continuousMap f y.1, hf y.1 y.2⟩, by fun_prop⟩)
      (TopCat.ofHom ⟨fun y => ⟨⟨Point.continuousMap f y.1.1, hf y.1.1 y.1.2⟩, y.2⟩, by fun_prop⟩)
      (by ext y; rfl)
  have hcomm : neighborhoodSupportInclusionPairMap (Set.subset_univ (V : Set (ComplexPoint X)))
      (ccm4_inverseAnalyticSupport f S : Set (ComplexPoint X)) ≫ ccm4_inverseSupportPairMap f S =
      φ ≫ neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint Z)))
        (S : Set (ComplexPoint Z)) := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext y <;> rfl
  rw [← ccm5_supportGerm_restriction_aux X (ccm4_inverseAnalyticSupport f S) V (2 * q) a ha]
  congr 1
  simp only [ccm4_supportedPullback, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  change relativeCohomologyMap ℚ (2 * q) _
    (relativeCohomologyMap ℚ (2 * q) (ccm4_inverseSupportPairMap f S)
      (supportedSingularClass Z S (2 * q) u)) = _
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomm,
    relativeCohomologyMap_comp, LinearMap.comp_apply, hu]
  apply CycleClassSmoothChartsProofsPart2.ccm5_chartNormalProjectionCoclass_pullback
  intro y
  exact hn y.1 y.2

set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_chartNormalProjectionCoclass_germ_eq
    {M E : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (q : ℕ) (e d : OpenPartialHomeomorph M (E × (Fin q → ℂ)))
    (S : Set M)
    (he : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hd : ∀ y ∈ d.source, y ∈ S ↔ (d y).2 = 0)
    (a : M) (hae : a ∈ e.source) (had : a ∈ d.source) (haS : a ∈ S)
    (ht : AnalyticAt ℂ (e.symm.trans d) (e a))
    (hti : AnalyticAt ℂ (e.symm.trans d).symm ((e.symm.trans d) (e a))) :
    supportRelativeCohomologyGerm (TopCat.of M) S (2 * q) ⟨e.source, e.open_source⟩ a hae
      (chartNormalProjectionCoclass E q e S he e.source (le_refl _)) =
    supportRelativeCohomologyGerm (TopCat.of M) S (2 * q) ⟨d.source, d.open_source⟩ a had
      (chartNormalProjectionCoclass E q d S hd d.source (le_refl _)) := by
  obtain ⟨W, hWe, hWd, haW, hW⟩ :=
    exists_open_chartNormalProjectionCoclass_eq q e d S he hd a hae
      ((he a hae).mp haS) had ht hti
  apply supportRelativeCohomologyGerm_eq_of_restrict_eq (TopCat.of M) S (2 * q)
    hWe hWd a haW
  exact (chartNormalProjectionCoclass_restrict E q e S he hWe (le_refl _)).trans
    (hW.trans (chartNormalProjectionCoclass_restrict E q d S hd hWd (le_refl _)).symm)

private theorem ccm5_base_component_restrict_normalChart_of_image_smooth
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) (x : Z.left)
    (hx : Order.coheight x = q) (a : ccm5_primeGoodOpen f x)
    (hsm : Point.map f a.1 ∈ cycleComponentSmoothSupportAmbientOpen Z x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint Z)
        ((Fin (dim Z.left - q) → ℂ) × (Fin q → ℂ)))
      (he : ∀ y ∈ e.source, y ∈ cycleComponentSupport Z x ↔ (e y).2 = 0),
      (Point.map f a.1) ∈ e.source ∧
      AnalyticAt ℂ ((localChart Z (dim Z.left) (Point.map f a.1)).symm.trans e)
        (localChart Z (dim Z.left) (Point.map f a.1) (Point.map f a.1)) ∧
      AnalyticAt ℂ ((localChart Z (dim Z.left) (Point.map f a.1)).symm.trans e).symm (e (Point.map f a.1)) ∧
      ∃ (W : Opens (ComplexPoint Z)) (_haW : (Point.map f a.1) ∈ W) (hWe : (W : Set (ComplexPoint Z)) ⊆ e.source),
        relativeCohomologyMap ℚ (2 * q)
          (neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint Z)) ⊆ Set.univ from Set.subset_univ _)
            (cycleComponentSupport Z x))
          (supportedSingularClass Z (cycleComponentAnalyticClosedSupport Z x) (2 * q)
            (cycleComponentSupportedInjectiveClass Z x hx)) =
        chartNormalProjectionCoclass (Fin (dim Z.left - q) → ℂ) q e
          (cycleComponentSupport Z x) he W hWe := by
  apply CycleClassSmoothChartsProofsPart3.ccm5_componentClass_restrict_normalChart Z q x hx (Point.map f a.1) hsm
  exact ccm4_flatPullbackPrime_support_le_aux f x z.1 z.2 hz

private theorem ccm5_normal_chart_reindex
    {M E F G : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (q : ℕ) (C : OpenPartialHomeomorph M E)
    (e : OpenPartialHomeomorph M (F × (Fin q → ℂ))) (L : F ≃L[ℂ] G)
    (a : M) (he : AnalyticAt ℂ (C.symm.trans e) (C a))
    (hei : AnalyticAt ℂ (C.symm.trans e).symm (e a)) :
    ∃ d : OpenPartialHomeomorph M (G × (Fin q → ℂ)),
      d.source = e.source ∧ (∀ y, (d y).2 = (e y).2) ∧
      AnalyticAt ℂ (C.symm.trans d) (C a) ∧
      AnalyticAt ℂ (C.symm.trans d).symm (d a) := by
  let R := L.prodCongr (ContinuousLinearEquiv.refl ℂ (Fin q → ℂ))
  let d := e.trans R.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨d, ?_, fun _ => rfl, ?_, ?_⟩
  · exact Set.inter_univ _
  · exact (R.toContinuousLinearMap.analyticAt _).comp he
  · have hi : AnalyticAt ℂ (C.symm.trans e).symm (R.symm (R (e a))) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hei
    exact hi.comp (R.symm.toContinuousLinearMap.analyticAt _)

private theorem ccm5_normal_chart_transition_analytic
    {M E F : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (C : OpenPartialHomeomorph M E) (e d : OpenPartialHomeomorph M F)
    (a : M) (haC : a ∈ C.source) (hae : a ∈ e.source) (had : a ∈ d.source)
    (he : AnalyticAt ℂ (C.symm.trans e) (C a))
    (hei : AnalyticAt ℂ (C.symm.trans e).symm (e a))
    (hd : AnalyticAt ℂ (C.symm.trans d) (C a))
    (hdi : AnalyticAt ℂ (C.symm.trans d).symm (d a)) :
    AnalyticAt ℂ (e.symm.trans d) (e a) ∧
      AnalyticAt ℂ (e.symm.trans d).symm ((e.symm.trans d) (e a)) := by
  have hcomp (u v : OpenPartialHomeomorph M F) (hau : a ∈ u.source)
      (hu : AnalyticAt ℂ (C.symm.trans u).symm (u a))
      (hv : AnalyticAt ℂ (C.symm.trans v) (C a)) :
      AnalyticAt ℂ (u.symm.trans v) (u a) := by
    have hv' : AnalyticAt ℂ (C.symm.trans v) ((C.symm.trans u).symm (u a)) := by
      change AnalyticAt ℂ (C.symm.trans v) (C (u.symm (u a)))
      rw [u.left_inv hau]
      exact hv
    apply (hv'.comp hu).congr
    have hc : ContinuousAt u.symm (u a) := u.continuousAt_symm (u.map_source hau)
    have hm : u.symm (u a) ∈ C.source := by rw [u.left_inv hau]; exact haC
    filter_upwards [hc (C.open_source.mem_nhds hm)] with w hw
    change v (C.symm (C (u.symm w))) = v (u.symm w)
    rw [C.left_inv hw]
  refine ⟨hcomp e d hae hei hd, ?_⟩
  have hval : (e.symm.trans d) (e a) = d a := by
    change d (e.symm (e a)) = d a
    rw [e.left_inv hae]
  rw [hval]
  exact hcomp d e had hdi he

private theorem ccm5_pullback_normal_chart
    {M N E F G K : Type} [TopologicalSpace M] [TopologicalSpace N]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (q : ℕ) (f : M → N) (hf : Continuous f)
    (C : OpenPartialHomeomorph M E) (D : OpenPartialHomeomorph N F)
    (d : OpenPartialHomeomorph N (G × (Fin q → ℂ)))
    (S : Set N) (hd : ∀ y ∈ d.source, y ∈ S ↔ (d y).2 = 0)
    (a : M) (haC : a ∈ C.source) (haD : f a ∈ D.source) (had : f a ∈ d.source)
    (φ : OpenPartialHomeomorph E (F × K))
    (haφ : C a ∈ φ.source) (hφf : ∀ v, (φ v).1 = D (f (C.symm v)))
    (hφ : AnalyticAt ℂ φ (C a)) (hφi : AnalyticAt ℂ φ.symm (φ (C a)))
    (hdA : AnalyticAt ℂ (D.symm.trans d) (D (f a)))
    (hdI : AnalyticAt ℂ (D.symm.trans d).symm (d (f a))) :
    ∃ e : OpenPartialHomeomorph M ((G × K) × (Fin q → ℂ)),
      a ∈ e.source ∧ e.source ⊆ C.source ∧
      (∀ y ∈ e.source, f y ∈ D.source) ∧
      (∀ y ∈ e.source, (e y).2 = (d (f y)).2) ∧
      (∀ y ∈ e.source, y ∈ f ⁻¹' S ↔ (e y).2 = 0) ∧
      AnalyticAt ℂ (C.symm.trans e) (C a) ∧
      AnalyticAt ℂ (C.symm.trans e).symm (e a) := by
  let g : E → F := fun v => D (f (C.symm v))
  let d' := D.symm.trans d
  have hga : g (C a) = D (f a) := by dsimp [g]; rw [C.left_inv haC]
  have hgd : g (C a) ∈ d'.source := by
    rw [hga]
    refine ⟨D.map_source haD, ?_⟩
    change D.symm (D (f a)) ∈ d.source
    rwa [D.left_inv haD]
  have hd'S : ∀ v ∈ d'.source, v ∈ D.symm ⁻¹' S ↔ (d' v).2 = 0 :=
    fun v hv => hd (D.symm v) hv.2
  have hd'I : AnalyticAt ℂ d'.symm (d' (g (C a))) := by
    change AnalyticAt ℂ d'.symm (d (D.symm (g (C a))))
    rw [hga, D.left_inv haD]
    exact hdI
  obtain ⟨e', hae', hn', he', hA', hI'⟩ := CycleClassSmoothChartsProofsPart3.ccm5_product_normal_chart q g φ hφf
    d' (D.symm ⁻¹' S) hd'S (C a) haφ hgd (hφ) hφi (hga.symm ▸ hdA) hd'I
  let e := (C.trans e').restrOpen (f ⁻¹' D.source) (D.open_source.preimage hf)
  have hae : a ∈ e.source := ⟨⟨haC, hae'⟩, haD⟩
  have hn : ∀ y ∈ e.source, (e y).2 = (d (f y)).2 := by
    intro y hy
    change (e' (C y)).2 = _
    rw [hn']
    change (d (D.symm (D (f (C.symm (C y)))))).2 = _
    rw [C.left_inv hy.1.1, D.left_inv hy.2]
  refine ⟨e, hae, fun y hy => hy.1.1, fun y hy => hy.2, hn, ?_, ?_, ?_⟩
  · intro y hy
    have h := he' (C y) hy.1.2
    change D.symm (D (f (C.symm (C y)))) ∈ S ↔ (e' (C y)).2 = 0 at h
    rw [C.left_inv hy.1.1, D.left_inv hy.2] at h
    exact h
  · apply hA'.congr
    filter_upwards [C.open_target.mem_nhds (C.map_source haC)] with v hv
    change e' v = e' (C (C.symm v))
    rw [C.right_inv hv]
  · change AnalyticAt ℂ (fun v => C (C.symm (e'.symm v))) (e' (C a))
    apply hI'.congr
    have hc : ContinuousAt e'.symm (e' (C a)) := e'.continuousAt_symm (e'.map_source hae')
    have hmem : e'.symm (e' (C a)) ∈ C.target := by
      rw [e'.left_inv hae']; exact C.map_source haC
    filter_upwards [hc (C.open_target.mem_nhds hmem)] with v hv
    exact (C.right_inv hv).symm

private theorem ccm5_smooth_pullback_normal_chart
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) (x : Z.left)
    (hx : Order.coheight x = q) (a : ComplexPoint X)
    (d : OpenPartialHomeomorph (ComplexPoint Z)
      ((Fin (dim Z.left - q) → ℂ) × (Fin q → ℂ)))
    (hd : ∀ y ∈ d.source, y ∈ cycleComponentSupport Z x ↔ (d y).2 = 0)
    (had : Point.map f a ∈ d.source)
    (hdA : AnalyticAt ℂ ((localChart Z (dim Z.left) (Point.map f a)).symm.trans d)
      (localChart Z (dim Z.left) (Point.map f a) (Point.map f a)))
    (hdI : AnalyticAt ℂ ((localChart Z (dim Z.left) (Point.map f a)).symm.trans d).symm
      (d (Point.map f a))) :
    ∃ e : OpenPartialHomeomorph (ComplexPoint X)
        ((Fin (dim X.left - q) → ℂ) × (Fin q → ℂ)),
      a ∈ e.source ∧
      (∀ y ∈ e.source, (e y).2 = (d (Point.map f y)).2) ∧
      (∀ y ∈ e.source, y ∈ ccm4_inverseAnalyticSupport f
        (cycleComponentAnalyticClosedSupport Z x) ↔ (e y).2 = 0) ∧
      AnalyticAt ℂ ((localChart X (dim X.left) a).symm.trans e)
        (localChart X (dim X.left) a a) ∧
      AnalyticAt ℂ ((localChart X (dim X.left) a).symm.trans e).symm (e a) := by
  let C := localChart X (dim X.left) a
  let D := localChart Z (dim Z.left) (Point.map f a)
  let g := inclusionInComplexCharts Z X f (dim X.left) (dim Z.left) a
  let A := fderiv ℂ g (C a)
  obtain ⟨φ, haφ, hφg, hφ, hφi, _⟩ :=
    CycleClassSmoothChartsProofsPart2.ccm5_smooth_chart_local_product X Z f (dim X.left) (dim Z.left) a
  obtain ⟨e, hae, _, _, hn, he, heA, heI⟩ := ccm5_pullback_normal_chart q
    (Point.map f) (Point.continuous_map f) C D d (cycleComponentSupport Z x) hd a
    (mem_localChart_source X (dim X.left) a)
    (mem_localChart_source Z (dim Z.left) (Point.map f a)) had
    φ haφ hφg hφ hφi hdA hdI
  have hq : q ≤ dim Z.left := by
    have h := SmoothOfRelativeDimension.coheight_le_complex (f := Z.hom) (d := dim Z.left) x
    rw [hx] at h
    exact_mod_cast h
  have hr := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  have hsurj : Function.Surjective A :=
    ccm5_smooth_chart_derivative_surjective_aux X Z f (dim X.left) (dim Z.left) a
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
  simp only [Module.finrank_fin_fun] at hr
  let L : ((Fin (dim Z.left - q) → ℂ) × A.ker) ≃L[ℂ] (Fin (dim X.left - q) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
      change dim Z.left + Module.finrank ℂ A.ker = dim X.left at hr
      omega)
  obtain ⟨e', hes, hen, hA, hI⟩ := ccm5_normal_chart_reindex q C e L a heA heI
  refine ⟨e', hes.symm ▸ hae, ?_, ?_, hA, hI⟩
  · intro y hy
    rw [hen]
    exact hn y (hes ▸ hy)
  · intro y hy
    rw [hen]
    exact he y (hes ▸ hy)

set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_enlarge_germ_normalChart
    (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {S T : Closeds (ComplexPoint X)} (hST : S ≤ T) (q : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : OpenPartialHomeomorph (ComplexPoint X) (E × (Fin q → ℂ)))
    (hd : ∀ y ∈ d.source, y ∈ S ↔ (d y).2 = 0)
    (U : Opens (ComplexPoint X))
    (hU : ∀ y ∈ U, y ∈ T ↔ y ∈ S)
    (W : Opens (ComplexPoint X)) (hW : (W : Set (ComplexPoint X)) ⊆ d.source)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) (2 * q))
    (hu : relativeCohomologyMap ℚ (2 * q)
      (neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint X)))
        (S : Set (ComplexPoint X))) (supportedSingularClass X S (2 * q) u) =
      chartNormalProjectionCoclass E q d (S : Set (ComplexPoint X)) hd W hW)
    (a : ComplexPoint X) (haW : a ∈ W) (haU : a ∈ U) :
    let e := d.restrOpen U U.isOpen
    let he : ∀ y ∈ e.source, y ∈ (T : Set (ComplexPoint X)) ↔ (e y).2 = 0 :=
      fun y hy => (hU y hy.2).trans (hd y hy.1)
    ccm5_supportGerm X T (2 * q) a (supportEnlarge X hST (2 * q) u) =
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (T : Set (ComplexPoint X)) (2 * q) ⟨e.source, e.open_source⟩ a ⟨hW haW, haU⟩
      (chartNormalProjectionCoclass E q e (T : Set (ComplexPoint X)) he e.source (le_refl _)) := by
  let e := d.restrOpen U U.isOpen
  have he : ∀ y ∈ e.source, y ∈ (T : Set (ComplexPoint X)) ↔ (e y).2 = 0 :=
    fun y hy => (hU y hy.2).trans (hd y hy.1)
  change ccm5_supportGerm X T (2 * q) a (supportEnlarge X hST (2 * q) u) =
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      (T : Set (ComplexPoint X)) (2 * q) ⟨e.source, e.open_source⟩ a ⟨hW haW, haU⟩
      (chartNormalProjectionCoclass E q e (T : Set (ComplexPoint X)) he e.source (le_refl _))
  let V : Opens (ComplexPoint X) := W ⊓ U
  have haV : a ∈ V := ⟨haW, haU⟩
  have hVW : (V : Set (ComplexPoint X)) ⊆ W := fun _ h => h.1
  have hVe : (V : Set (ComplexPoint X)) ⊆ (d.restrOpen U U.isOpen).source :=
    fun y hy => ⟨hW hy.1, hy.2⟩
  rw [← ccm5_supportGerm_restriction_aux X T V (2 * q) a haV]
  rw [← supportRelativeCohomologyGerm_restrict (TopCat.of (ComplexPoint X))
    (T : Set (ComplexPoint X)) (2 * q) (U := V)
    (V := ⟨(d.restrOpen U U.isOpen).source, (d.restrOpen U U.isOpen).open_source⟩) hVe a haV]
  congr 1
  rw [supportedSingularClass_restrict]
  have hc : neighborhoodSupportInclusionPairMap (Set.subset_univ (V : Set (ComplexPoint X)))
      (T : Set (ComplexPoint X)) ≫ neighborhoodSupportEnlargePairMap _ (SetLike.coe_subset_coe.mpr hST) =
    neighborhoodSupportEnlargePairMap (V : Set (ComplexPoint X)) (SetLike.coe_subset_coe.mpr hST) ≫
      neighborhoodSupportInclusionPairMap hVW (S : Set (ComplexPoint X)) ≫
      neighborhoodSupportInclusionPairMap (Set.subset_univ (W : Set (ComplexPoint X)))
        (S : Set (ComplexPoint X)) := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  erw [hc]
  rw [relativeCohomologyMap_comp, LinearMap.comp_apply, relativeCohomologyMap_comp,
    LinearMap.comp_apply]
  have huv := (congrArg (relativeCohomologyMap ℚ (2 * q)
    (neighborhoodSupportInclusionPairMap hVW (S : Set (ComplexPoint X)))) hu).trans
    (chartNormalProjectionCoclass_restrict E q d (S : Set (ComplexPoint X)) hd hVW hW)
  have hen := congrArg (relativeCohomologyMap ℚ (2 * q)
    (neighborhoodSupportEnlargePairMap (V : Set (ComplexPoint X))
      (SetLike.coe_subset_coe.mpr hST))) huv
  have hp := CycleClassSmoothChartsProofsPart2.ccm5_chartNormalProjectionCoclass_pullback E E q e d
    (T : Set (ComplexPoint X)) (S : Set (ComplexPoint X)) he hd V V hVe (hVW.trans hW)
    (neighborhoodSupportEnlargePairMap (V : Set (ComplexPoint X))
      (SetLike.coe_subset_coe.mpr hST)) (fun _ => rfl)
  exact hen.trans (hp.trans (chartNormalProjectionCoclass_restrict E q e
    (T : Set (ComplexPoint X)) he hVe (le_refl _)).symm)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem ccm5_submersion_germ_on_support_of_image_smooth
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) (x : Z.left)
    (hx : Order.coheight x = q) (a : ccm5_primeGoodOpen f x)
    (hsm : Point.map f a.1 ∈ cycleComponentSmoothSupportAmbientOpen Z x)
    (z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0})
    (hz : a.1 ∈ cycleComponentAnalyticClosedSupport X z.1) :
    ccm5_supportGerm X
      (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x))
      (2 * q) a.1
      (ccm4_supportedPullback f (cycleComponentAnalyticClosedSupport Z x) (2 * q)
        (cycleComponentSupportedInjectiveClass Z x hx)) =
    ccm5_supportGerm X
      (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x))
      (2 * q) a.1
      (supportEnlarge X (ccm4_flatPullbackPrime_support_le_aux f x z.1 z.2) (2 * q)
        (cycleComponentSupportedInjectiveClass X z.1
          (ccm3_flatPullbackPrime_codimension f q x hx z.1 z.2))) := by
  obtain ⟨d, hd, had, hdA, hdI, W, haW, hWd, hu⟩ :=
    ccm5_base_component_restrict_normalChart_of_image_smooth f q x hx a hsm z hz
  obtain ⟨e, hae, hn, he, heA, heI⟩ :=
    ccm5_smooth_pullback_normal_chart f q x hx a.1 d hd had hdA hdI
  obtain ⟨U, haU, _, hU⟩ := CycleClassSmoothChartsProofsPart3.ccm5_primeGoodOpen_component_neighborhood f x a z hz
  have haz : a.1 ∈ cycleComponentSmoothSupportAmbientOpen X z.1 := by
    simpa only [Equiv.apply_symm_apply] using
      CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_mem_smoothSupport f x a ((ccm5_primeEnumeration f x).symm z)
  obtain ⟨d₂, hd₂, had₂, hd₂A, hd₂I, W₂, haW₂, hW₂, hu₂⟩ :=
    CycleClassSmoothChartsProofsPart3.ccm5_componentClass_restrict_normalChart X q z.1
      (ccm3_flatPullbackPrime_codimension f q x hx z.1 z.2) a.1 haz hz
  let T := ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x)
  let d₃ := d₂.restrOpen U U.isOpen
  have hd₃ : ∀ y ∈ d₃.source, y ∈ (T : Set (ComplexPoint X)) ↔ (d₃ y).2 = 0 :=
    fun y hy => (hU y hy.2).trans (hd₂ y hy.1)
  have had₃ : a.1 ∈ d₃.source := ⟨had₂, haU⟩
  have hc := ccm5_enlarge_germ_normalChart X
    (ccm4_flatPullbackPrime_support_le_aux f x z.1 z.2) q
    (Fin (dim X.left - q) → ℂ) d₂ hd₂ U hU W₂ hW₂
    (cycleComponentSupportedInjectiveClass X z.1
      (ccm3_flatPullbackPrime_codimension f q x hx z.1 z.2)) hu₂ a.1 haW₂ haU
  have ht := ccm5_normal_chart_transition_analytic (localChart X (dim X.left) a.1)
    e d₃ a.1 (mem_localChart_source X (dim X.left) a.1) hae had₃
    heA heI hd₂A hd₂I
  have hov := ccm5_chartNormalProjectionCoclass_germ_eq q e d₃
    (T : Set (ComplexPoint X)) he hd₃ a.1 hae had₃
    (ccm4_flatPullbackPrime_support_le_aux f x z.1 z.2 hz) ht.1 ht.2
  let V : Opens (ComplexPoint X) :=
    ⟨e.source ∩ Point.map f ⁻¹' (W : Set (ComplexPoint Z)),
      e.open_source.inter (W.isOpen.preimage (Point.continuous_map f))⟩
  have haV : a.1 ∈ V := ⟨hae, haW⟩
  have hVe : (V : Set (ComplexPoint X)) ⊆ e.source := fun _ h => h.1
  have hp := ccm5_supportedPullback_germ_normalChart f
    (cycleComponentAnalyticClosedSupport Z x) q
    (Fin (dim X.left - q) → ℂ) (Fin (dim Z.left - q) → ℂ)
    e d he hd V W hVe hWd (fun _ h => h.2)
    (fun y hy => (hn y hy.1).symm) (cycleComponentSupportedInjectiveClass Z x hx)
    hu a.1 haV
  have hr := supportRelativeCohomologyGerm_restrict (TopCat.of (ComplexPoint X))
    (T : Set (ComplexPoint X)) (2 * q) (U := V)
    (V := ⟨e.source, e.open_source⟩) hVe a.1 haV
    (chartNormalProjectionCoclass (Fin (dim X.left - q) → ℂ) q e
      (T : Set (ComplexPoint X)) he e.source (le_refl _))
  have hrest := chartNormalProjectionCoclass_restrict (Fin (dim X.left - q) → ℂ)
    q e (T : Set (ComplexPoint X)) he hVe (le_refl _)
  have hr' := (congrArg (supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
    (T : Set (ComplexPoint X)) (2 * q) V a.1 haV) hrest).symm.trans hr
  exact hp.trans (hr'.trans (hov.trans hc.symm))

/-- Smooth pullback preserves normalized component germs on the separated open.
Source: complex submersion charts, normal-projection coclass functoriality,
and generic length of a reduced smooth inverse-image component. -/
theorem ccm5_submersion_normalized_germ_aux
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) (x : Z.left)
    (hx : Order.coheight x = q) (a : ccm5_primeGoodOpen f x) :
    ccm5_supportGerm X
      (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x))
      (2 * q) a.1
      (ccm4_supportedPullback f (cycleComponentAnalyticClosedSupport Z x) (2 * q)
        (cycleComponentSupportedInjectiveClass Z x hx)) =
      ∑ᶠ z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
        ccm5_supportGerm X
          (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x))
          (2 * q) a.1
          (ccm3_flatPullbackPrime f.left x z.1 •
            supportEnlarge X (ccm4_flatPullbackPrime_support_le_aux f x z.1 z.2) (2 * q)
              (cycleComponentSupportedInjectiveClass X z.1
                (ccm3_flatPullbackPrime_codimension f q x hx z.1 z.2))) := by
  classical
  by_cases haS : a.1 ∈
      (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x) :
        Set (ComplexPoint X))
  · obtain ⟨z, hz, _⟩ := CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_unique_component f x a haS
    rw [CycleClassSmoothChartsProofsPart2.ccm5_primeGoodOpen_sum_eq_component f q x hx a z hz]
    exact ccm5_submersion_germ_on_support_of_image_smooth f q x hx a (ccm5_primeGoodOpen_image_mem_smoothSupport f q x hx a haS) z hz
  · have hzero (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X))
        (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x))
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
          (AddCommGrpCat.of ℚ)) (2 * q)) :
        ccm5_supportGerm X
          (ccm4_inverseAnalyticSupport f (cycleComponentAnalyticClosedSupport Z x))
          (2 * q) a.1 u = 0 := by
      apply supportRelativeCohomologyGerm_eq_zero_of_not_mem
      · exact (ccm4_inverseAnalyticSupport f
          (cycleComponentAnalyticClosedSupport Z x)).isClosed
      · exact haS
    rw [hzero]
    rw [finsum_congr (fun z => hzero _), finsum_zero]

/-- Supported pullback of a prime cycle with its actual generic-length coefficients.
Source: Fulton, *Intersection Theory*, second edition, §1.7; complex local orientations. -/
theorem ccm5_ccm4_supportedPullback_prime_aux {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) (x : Z.left)
    (hx : Order.coheight x = q) :
    ccm4_supportedPullback f (cycleComponentAnalyticClosedSupport Z x) (2 * q)
        (cycleComponentSupportedInjectiveClass Z x hx) =
      ∑ᶠ z : {z : X.left // ccm3_flatPullbackPrime f.left x z ≠ 0},
        ccm3_flatPullbackPrime f.left x z.1 •
          supportEnlarge X (ccm4_flatPullbackPrime_support_le_aux f x z.1 z.2) (2 * q)
            (cycleComponentSupportedInjectiveClass X z.1
              (ccm3_flatPullbackPrime_codimension f q x hx z.1 z.2)) := by
  apply ccm5_primeGoodOpen_germs_injective_aux f q x hx
  funext a
  change ccm5_supportGerm X _ (2 * q) a.1 _ = ccm5_supportGerm X _ (2 * q) a.1 _
  rw [map_finsum _ (Set.toFinite _)]
  exact ccm5_submersion_normalized_germ_aux f q x hx a

end HodgeLean.Adapters
