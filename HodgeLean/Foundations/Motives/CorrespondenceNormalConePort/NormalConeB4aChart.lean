module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aHomotopyCentre
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.StandardEtale
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

theorem a3b4a_isPushout_mvPolynomial {R : Type} [CommRing R] (φ : ℂ →+* R) (r : ℕ) :
    IsPushout (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin r) ℂ)))
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin r) R))
      (CommRingCat.ofHom (MvPolynomial.map φ)) := by
  let _ : Algebra ℂ R := φ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin r) ℂ) (MvPolynomial (Fin r) R) :=
    MvPolynomial.algebraMvPolynomial
  have h := CommRingCat.isPushout_of_isPushout ℂ R (MvPolynomial (Fin r) ℂ)
    (MvPolynomial (Fin r) R)
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) rfl rfl rfl ?_
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
    rfl
  · intro i
    simp

section Bundle
variable {E S : Scheme.{0}} {pS : S ⟶ Spec (CommRingCat.of ℂ)} {π : E ⟶ S} {r : ℕ}

def a3b4a_bundleCoord (pS : S ⟶ Spec (CommRingCat.of ℂ)) (π : E ⟶ S) (U : S.affineOpens)
    (t : Fin r → Γ(E, π ⁻¹ᵁ U.1)) :
    (π ⁻¹ᵁ U.1).toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) ℂ)) :=
  ((π ⁻¹ᵁ U.1).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (π.app U.1).hom t))) ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.map (a3b2_fieldMap ℂ S pS U.1)))

theorem a3b4a_bundle_isPullback (U : S.affineOpens) (t : Fin r → Γ(E, π ⁻¹ᵁ U.1))
    (hiso : IsIso ((π ⁻¹ᵁ U.1).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (π.app U.1).hom t)))) :
    IsPullback (π ∣_ U.1) (a3b4a_bundleCoord pS π U t) (U.1.ι ≫ pS)
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin r) ℂ)))) := by
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (a3b4a_isPushout_mvPolynomial (a3b2_fieldMap ℂ S pS U.1) r)
  let ε := asIso ((π ⁻¹ᵁ U.1).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (π.app U.1).hom t)))
  have key : ε.hom ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = π ∣_ U.1 ≫ U.1.toSpecΓ := by
    rw [asIso_hom, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      MvPolynomial.eval₂Hom_comp_C, CommRingCat.ofHom_hom, Scheme.Opens.toSpecΓ_naturality]
  refine h.of_iso ε.symm U.2.isoSpec.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, key, Category.assoc]
    rw [IsAffineOpen.toSpecΓ_isoSpec_inv U.2, Category.comp_id]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
    rfl
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [← a3b2_fromSpec_comp ℂ pS U.2]
    exact (IsAffineOpen.isoSpec_inv_ι_assoc U.2 _).symm
  · rfl

def a3b4a_bundleSection (pS : S ⟶ Spec (CommRingCat.of ℂ)) (π : E ⟶ S) (U : S.affineOpens)
    (t : Fin r → Γ(E, π ⁻¹ᵁ U.1)) (m : Fin r) : Γ(E, (π ⁻¹ᵁ U.1).ι ''ᵁ ⊤) :=
  ((π ⁻¹ᵁ U.1).ι.appIso ⊤).inv
    ((a3b4a_bundleCoord pS π U t).appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X m)))

def a3b4a_bundleFibreCoord (pS : S ⟶ Spec (CommRingCat.of ℂ)) (π : E ⟶ S) (U : S.affineOpens)
    (t : Fin r → Γ(E, π ⁻¹ᵁ U.1)) (z : ComplexPoint (Over.mk (π ≫ pS))) : Fin r → ℂ :=
  fun m => Point.evaluate ((π ⁻¹ᵁ U.1).ι ''ᵁ ⊤) (a3b4a_bundleSection pS π U t m) z

def a3b4a_bundleProj (pS : S ⟶ Spec (CommRingCat.of ℂ)) (π : E ⟶ S) (U : S.Opens)
    (z : {z : ComplexPoint (Over.mk (π ≫ pS)) // z ∈ Point.overOpen (R := ℂ) (X := Over.mk (π ≫ pS)) (π ⁻¹ᵁ U)}) :
    {y : ComplexPoint (Over.mk pS) // y ∈ Point.overOpen (R := ℂ) (X := Over.mk pS) U} :=
  ⟨Point.map (Over.homMk π rfl : Over.mk (π ≫ pS) ⟶ Over.mk pS) z.1, z.2⟩

instance a3b4a_affineSpace_locallyOfFiniteType (r : ℕ) :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin r) ℂ)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap ℂ (MvPolynomial (Fin r) ℂ)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

theorem a3b4a_bundle_isHomeomorph [LocallyOfFiniteType pS] (U : S.affineOpens)
    (t : Fin r → Γ(E, π ⁻¹ᵁ U.1))
    (hiso : IsIso ((π ⁻¹ᵁ U.1).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (π.app U.1).hom t)))) :
    IsHomeomorph (fun z : {z : ComplexPoint (Over.mk (π ≫ pS)) //
        z ∈ Point.overOpen (R := ℂ) (X := Over.mk (π ≫ pS)) (π ⁻¹ᵁ U.1)} =>
      (a3b4a_bundleProj pS π U.1 z, a3b4a_bundleFibreCoord pS π U t z.1)) := by
  have hP := a3b4a_bundle_isPullback (pS := pS) U t hiso
  have ha : π ∣_ U.1 ≫ U.1.ι ≫ pS = (π ⁻¹ᵁ U.1).ι ≫ π ≫ pS := by
    rw [morphismRestrict_ι_assoc]
  have h2 := a3b4a_isHomeomorph_pair' hP ha (hP.w.symm.trans ha)
  let H1 := ComplexPoint.openHomeomorph (Over.mk (π ≫ pS)) (π ⁻¹ᵁ U.1)
  let H3 := ComplexPoint.openHomeomorph (Over.mk pS) U.1
  let H4 := (ComplexPoint.affineSpecHomeomorph (MvPolynomial (Fin r) ℂ)).trans
    (ComplexAlgHom.mvPolynomialAlgHomHomeomorph r)
  have h := (H3.prodCongr H4).isHomeomorph.comp (h2.comp H1.symm.isHomeomorph)
  convert h using 1
  funext z
  obtain ⟨z', rfl⟩ := H1.surjective z
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    change Point.map _ (Point.map _ z') = Point.map _ (Point.map _ z')
    rw [← Point.map_comp_apply, ← Point.map_comp_apply]
    congr 1
    ext1
    simp
  · funext m
    change Point.evaluate _ _ (Point.map (ComplexPoint.openInclusion _ _) z') =
      ComplexPoint.affineSpecEquiv _ (Point.map _ z') (MvPolynomial.X m)
    rw [a3b4a_bundleSection, ComplexPoint.evaluate_openEquiv, ComplexPoint.affineSpecEquiv_apply,
      Point.evaluate_map]
    rfl

end Bundle

section Chart

def a3b4a_appendHomeomorph (a c r : ℕ) :
    ((Fin a → ℂ) × (Fin c → ℂ)) × (Fin r → ℂ) ≃ₜ (Fin (a + r) → ℂ) × (Fin c → ℂ) where
  toFun p := (Fin.append p.1.1 p.2, p.1.2)
  invFun q := ((fun i => q.1 (Fin.castAdd r i), q.2), fun j => q.1 (Fin.natAdd a j))
  left_inv p := by simp
  right_inv q := by simp [Fin.append_castAdd_natAdd]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {E S : Scheme.{0}} {pS : S ⟶ Spec (CommRingCat.of ℂ)} {π : E ⟶ S} {r : ℕ}
  [LocallyOfFiniteType pS]

def a3b4a_overOpens {X : Over (Spec (CommRingCat.of ℂ))} (U : X.left.Opens) :
    TopologicalSpace.Opens (ComplexPoint X) :=
  ⟨Point.overOpen U, Point.isOpen_overOpen U⟩

theorem a3b4a_subtypeCoe_symm_apply {X : Type*} [TopologicalSpace X]
    (s : TopologicalSpace.Opens X) (hs : Nonempty s) {z : X} (hz : z ∈ s) :
    (s.openPartialHomeomorphSubtypeCoe hs).symm z = ⟨z, hz⟩ := by
  apply Subtype.ext
  have := (s.openPartialHomeomorphSubtypeCoe hs).right_inv (x := z) (by simpa using hz)
  simpa using this

def a3b4a_chartOfEmbedding {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (s : TopologicalSpace.Opens X) (hne : Nonempty s) (F : s → Y)
    (hF : Topology.IsOpenEmbedding F) (e₂ : OpenPartialHomeomorph Y Z) :
    OpenPartialHomeomorph X Z :=
  (s.openPartialHomeomorphSubtypeCoe hne).symm.trans
    ((@Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ _ hF hne).trans e₂)

theorem a3b4a_chartOfEmbedding_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (s : TopologicalSpace.Opens X) (hne : Nonempty s) (F : s → Y)
    (hF : Topology.IsOpenEmbedding F) (e₂ : OpenPartialHomeomorph Y Z) {z : X} (hz : z ∈ s) :
    a3b4a_chartOfEmbedding s hne F hF e₂ z = e₂ (F ⟨z, hz⟩) := by
  simp only [a3b4a_chartOfEmbedding, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    a3b4a_subtypeCoe_symm_apply s hne hz]
  rfl

theorem a3b4a_chartOfEmbedding_source {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (s : TopologicalSpace.Opens X) (hne : Nonempty s) (F : s → Y)
    (hF : Topology.IsOpenEmbedding F) (e₂ : OpenPartialHomeomorph Y Z) (z : X) :
    z ∈ (a3b4a_chartOfEmbedding s hne F hF e₂).source ↔ ∃ hz : z ∈ s, F ⟨z, hz⟩ ∈ e₂.source := by
  simp only [a3b4a_chartOfEmbedding, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
    Set.mem_inter_iff, Set.mem_preimage, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
    Set.univ_inter]
  constructor
  · rintro ⟨hz, h⟩
    rw [a3b4a_subtypeCoe_symm_apply s hne hz] at h
    exact ⟨hz, h⟩
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    rw [a3b4a_subtypeCoe_symm_apply s hne hz]
    exact h

open HodgeLean.Foundations.Analytic in

theorem a3b4a_flatteningChart_of_isVectorBundle
    {E S : Scheme.{0}} (pS : S ⟶ Spec (CommRingCat.of ℂ)) (π : E ⟶ S)
    [LocallyOfFiniteType pS] [QuasiCompact pS] [IsSeparated pS]
    [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]
    (r : ℕ) (hπ : a3b3_IsVectorBundle π r) {a c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint (Over.mk pS)) ((Fin a → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart pS e) (x : ComplexPoint (Over.mk pS)) (hx : x ∈ e.source) :
    ∃ (W : Set (ComplexPoint (Over.mk pS)))
      (E' : OpenPartialHomeomorph (ComplexPoint (Over.mk (π ≫ pS)))
        ((Fin (a + r) → ℂ) × (Fin c → ℂ))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ e.source ∧ a3b4_IsHolChart (π ≫ pS) E' ∧
        ∀ z : ComplexPoint (Over.mk (π ≫ pS)), a3b4_anMap (q' := pS) π rfl z ∈ W →
          z ∈ E'.source ∧ (E' z).2 = (e (a3b4_anMap (q' := pS) π rfl z)).2 := by
  have : LocallyOfFiniteType (Over.mk pS).hom := ‹LocallyOfFiniteType pS›
  have : QuasiCompact (Over.mk pS).hom := ‹QuasiCompact pS›
  have : IsSeparated (Over.mk pS).hom := ‹IsSeparated pS›
  have : LocallyOfFiniteType (Over.mk (π ≫ pS)).hom :=
    (inferInstance : LocallyOfFiniteType (π ≫ pS))
  have : QuasiCompact (Over.mk (π ≫ pS)).hom := (inferInstance : QuasiCompact (π ≫ pS))
  have : IsSeparated (Over.mk (π ≫ pS)).hom := (inferInstance : IsSeparated (π ≫ pS))
  obtain ⟨ι, U, t, hU, hiso, -⟩ := hπ
  obtain ⟨i, hi⟩ := hU x.underlying
  have hΘ := a3b4a_bundle_isHomeomorph (pS := pS) (π := π) (U i) (t i) (hiso i)
  let Θ := hΘ.homeomorph
  let Ov := a3b4a_overOpens (X := Over.mk (π ≫ pS)) (π ⁻¹ᵁ (U i).1)
  let F : Ov → ComplexPoint (Over.mk pS) × (Fin r → ℂ) := fun z => ((Θ z).1.1, (Θ z).2)
  have hF : Topology.IsOpenEmbedding F :=
    ((IsOpen.isOpenEmbedding_subtypeVal (a3b4a_overOpens (X := Over.mk pS) (U i).1).2).prodMap
      Topology.IsOpenEmbedding.id).comp Θ.isOpenEmbedding
  have hne : Nonempty Ov := ⟨Θ.symm (⟨x, hi⟩, 0)⟩
  let πc := (Over.homMk π rfl : Over.mk (π ≫ pS) ⟶ Over.mk pS)
  let τ := a3b4a_bundleFibreCoord pS π (U i) (t i)
  have hFv : ∀ z (hz : z ∈ Ov), F ⟨z, hz⟩ = (Point.map πc z, τ z) := fun z hz => rfl
  let e₂ := (e.prod (OpenPartialHomeomorph.refl (Fin r → ℂ))).trans
    (a3b4a_appendHomeomorph a c r).toOpenPartialHomeomorph
  let E' := a3b4a_chartOfEmbedding Ov hne F hF e₂
  have hsrc : ∀ z, z ∈ E'.source ↔ z ∈ Ov ∧ Point.map πc z ∈ e.source := by
    intro z
    rw [a3b4a_chartOfEmbedding_source]
    constructor
    · rintro ⟨hz, h⟩
      rw [hFv z hz] at h
      simp only [e₂, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
        Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
        Set.mem_prod] at h
      exact ⟨hz, h.1⟩
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      rw [hFv z hz]
      simp only [e₂, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
        Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
        Set.mem_prod, OpenPartialHomeomorph.refl_source, Set.mem_univ, and_true]
      exact h
  have hval : ∀ z (hz : z ∈ Ov),
      E' z = (Fin.append (e (Point.map πc z)).1 (τ z), (e (Point.map πc z)).2) := by
    intro z hz
    rw [a3b4a_chartOfEmbedding_apply _ _ _ _ _ hz, hFv z hz]
    rfl
  have hA : ∀ g : e.source → ℂ, (f4_analytification (Over.mk pS)).IsHolFun g →
      (f4_analytification (Over.mk (π ≫ pS))).IsHolFun
        (fun y : E'.source => g ⟨Point.map πc y, ((hsrc y).1 y.2).2⟩) := by
    intro g hg
    have h1 := (f4_map_isHom πc).2 e.source e.open_source g hg
    exact anb_isHolFun_restrict _ (fun y hy => ((hsrc y).1 hy).2) h1
  have hB : ∀ m, (f4_analytification (Over.mk (π ≫ pS))).IsHolFun
      (fun y : E'.source => τ y m) := by
    intro m
    have h1 := f4_isHolFun_evaluate (Over.mk (π ≫ pS)) ((π ⁻¹ᵁ (U i).1).ι ''ᵁ ⊤)
      (a3b4a_bundleSection pS π (U i) (t i) m)
    refine anb_isHolFun_restrict _ (fun y hy => ?_) h1
    change y.underlying ∈ (π ⁻¹ᵁ (U i).1).ι ''ᵁ ⊤
    rw [Scheme.Opens.ι_image_top]
    exact ((hsrc y).1 hy).1
  refine ⟨e.source ∩ Point.overOpen (U i).1, E',
    e.open_source.inter (Point.isOpen_overOpen _), ⟨hx, hi⟩, Set.inter_subset_left, ?_, ?_⟩
  · refine ⟨fun j => ?_, fun j => ?_⟩
    · have hfun : (fun y : E'.source => (E' y).1 j) =
          fun y : E'.source => Fin.append (e (Point.map πc y.1)).1 (τ y.1) j :=
        funext fun y => by rw [hval y ((hsrc y).1 y.2).1]
      rw [hfun]
      induction j using Fin.addCases with
      | left k =>
        simp only [Fin.append_left]
        exact hA (fun y => (e y).1 k) (he.1 k)
      | right m =>
        simp only [Fin.append_right]
        exact hB m
    · have hfun : (fun y : E'.source => (E' y).2 j) =
          fun y : E'.source => (e (Point.map πc y.1)).2 j :=
        funext fun y => by rw [hval y ((hsrc y).1 y.2).1]
      rw [hfun]
      exact hA (fun y => (e y).2 j) (he.2 j)
  · intro z hz
    have hzO : z ∈ Ov := hz.2
    refine ⟨(hsrc z).2 ⟨hzO, hz.1⟩, ?_⟩
    rw [hval z hzO]
    rfl

end Chart

end HodgeLean.Adapters
