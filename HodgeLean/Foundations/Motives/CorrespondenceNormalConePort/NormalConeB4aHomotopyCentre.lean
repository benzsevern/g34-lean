module

public import HodgeLean.Adapters.NormalConeB4aDefs
public import HodgeLean.Adapters.NormalConeB2Glue
public import Mathlib.RingTheory.PolynomialAlgebra
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import HodgeLean.Foundations.Library.Analytic.Analytification
public import Mathlib.Algebra.Category.Ring.Constructions

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

section Ring
variable {R : Type} [CommRing R]

theorem a3b4a_deformationAlgebra_bot_eq :
    a3cc3_deformationAlgebra (⊥ : Ideal R) = (Polynomial.toLaurentAlg (R := R)).range := by
  rw [a3cc3_deformationAlgebra]
  have h1 : (fun a : R => LaurentPolynomial.C a * LaurentPolynomial.T (-1)) ''
      ((⊥ : Ideal R) : Set R) = {0} := by
    simp
  have h2 : (Polynomial.toLaurentAlg (R := R)) = Polynomial.aeval (LaurentPolynomial.T 1) := by
    ext; simp
  rw [h1, h2, ← Algebra.adjoin_singleton_eq_range_aeval]
  exact le_antisymm (Algebra.adjoin_le (Set.union_subset Algebra.subset_adjoin
    (Set.singleton_subset_iff.2 (Subalgebra.zero_mem _))))
    (Algebra.adjoin_mono Set.subset_union_left)

def a3b4a_polyEquivDeformationBot :
    Polynomial R ≃ₐ[R] a3cc3_deformationAlgebra (⊥ : Ideal R) :=
  (AlgEquiv.ofInjective (Polynomial.toLaurentAlg (R := R)) Polynomial.toLaurent_injective).trans
    (Subalgebra.equivOfEq _ _ a3b4a_deformationAlgebra_bot_eq.symm)

theorem a3b4a_polyEquivDeformationBot_coe (p : Polynomial R) :
    (a3b4a_polyEquivDeformationBot p : LaurentPolynomial R) = Polynomial.toLaurent p := rfl

theorem a3b4a_polyEquivDeformationBot_X :
    a3b4a_polyEquivDeformationBot (R := R) Polynomial.X = a3cc3_parameter ⊥ := by
  apply Subtype.ext
  rw [a3b4a_polyEquivDeformationBot_coe]
  simp [a3cc3_parameter]

theorem a3b4a_isPushout_deformationAlgebra_bot (φ : ℂ →+* R) (J : Ideal R) (hJ : J = ⊥) :
    IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))
      (CommRingCat.ofHom (algebraMap R (a3cc3_deformationAlgebra J)))
      (CommRingCat.ofHom (a3b2_lineMap ℂ φ J)) := by
  subst hJ
  let _ : Algebra ℂ R := φ.toAlgebra
  let _ : Algebra (Polynomial ℂ) (Polynomial R) := Polynomial.algebra ℂ R
  have h := CommRingCat.isPushout_of_isPushout ℂ R (Polynomial ℂ) (Polynomial R)
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (a3b4a_polyEquivDeformationBot (R := R)).toRingEquiv.toCommRingCatIso rfl rfl ?_ ?_
  · apply CommRingCat.hom_ext
    refine RingHom.ext fun r => Subtype.ext ?_
    change Polynomial.toLaurent (Polynomial.C r) = _
    simp
  · apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      apply Subtype.ext
      change Polynomial.toLaurent (Polynomial.map φ (Polynomial.C a)) = _
      simp [a3b2_lineMap]
    · apply Subtype.ext
      change Polynomial.toLaurent (Polynomial.map φ Polynomial.X) = _
      simp [a3b2_lineMap, a3cc3_parameter]

end Ring

section Scheme

theorem a3b4a_isPullback_of_affineOpens {M V L S : Scheme.{0}} (toX : M ⟶ V) (toL : M ⟶ L)
    (f : V ⟶ S) (g : L ⟶ S) (w : toX ≫ f = toL ≫ g)
    (H : ∀ U : V.affineOpens, IsPullback (toX ∣_ U.1) ((toX ⁻¹ᵁ U.1).ι ≫ toL) (U.1.ι ≫ f) g) :
    IsPullback toX toL f g := by
  let φ : M ⟶ pullback f g := pullback.lift toX toL w
  have hφ : IsIso φ := by
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme.{0}) (f := φ)
      (fun U : V.affineOpens => (pullback.fst f g) ⁻¹ᵁ U.1)
      (by rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top,
        Scheme.Hom.preimage_top])).mpr fun U => ?_
    let W := (pullback.fst f g) ⁻¹ᵁ U.1
    have S1 := (isPullback_morphismRestrict (pullback.fst f g) U.1).paste_vert
      (IsPullback.of_hasPullback f g)
    have heq : toX ⁻¹ᵁ U.1 = φ ⁻¹ᵁ W := by
      rw [← Scheme.Hom.comp_preimage, pullback.lift_fst]
    have S2 : IsPullback (φ ∣_ W ≫ pullback.fst f g ∣_ U.1) ((φ ⁻¹ᵁ W).ι ≫ toL)
        (U.1.ι ≫ f) g := by
      refine (H U).of_iso (M.isoOfEq heq) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · rw [← cancel_mono U.1.ι]
        simp [φ, W]
      · simp
      · simp
      · simp
    have he : (S2.isoIsPullback _ _ S1).hom = φ ∣_ W := by
      apply S1.hom_ext
      · rw [IsPullback.isoIsPullback_hom_fst]
      · rw [IsPullback.isoIsPullback_hom_snd, morphismRestrict_ι_assoc]
        simp [φ]
    change IsIso (φ ∣_ W)
    rw [← he]
    infer_instance
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso φ) (by simp [φ]) (by simp [φ])

variable {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of ℂ)}

theorem a3b4a_comap_subschemeι (I : X.IdealSheafData) : I.comap I.subschemeι = ⊥ :=
  le_bot_iff.mp (Scheme.IdealSheafData.le_map_iff_comap_le.mp (by
    rw [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι]))

theorem a3b4a_centreFamily_isPullback_chart (I : X.IdealSheafData)
    (DI : A3b2Deformation ℂ I.subscheme (I.subschemeι ≫ p) (I.comap I.subschemeι))
    (U : I.subscheme.affineOpens) :
    IsPullback (DI.toX ∣_ U.1) ((DI.toX ⁻¹ᵁ U.1).ι ≫ DI.toLine) (U.1.ι ≫ I.subschemeι ≫ p)
      (a3b2_lineToBase ℂ) := by
  have hJ : (I.comap I.subschemeι).ideal U = ⊥ := by
    rw [a3b4a_comap_subschemeι]; rfl
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (a3b4a_isPushout_deformationAlgebra_bot
      (a3b2_fieldMap ℂ I.subscheme (I.subschemeι ≫ p) U.1) _ hJ)
  refine h.of_iso (DI.chart U).symm U.2.isoSpec.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, DI.chart_toX U,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
    exact DI.chart_toLine U
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [← a3b2_fromSpec_comp ℂ (I.subschemeι ≫ p) U.2]
    exact (IsAffineOpen.isoSpec_inv_ι_assoc U.2 _).symm
  · rfl

end Scheme

section Points

def a3b4a_polyAlgHomHomeomorph : (Polynomial ℂ →ₐ[ℂ] ℂ) ≃ₜ ℂ where
  toFun φ := φ Polynomial.X
  invFun s := Polynomial.aeval s
  left_inv φ := Polynomial.algHom_ext (by simp)
  right_inv s := by simp
  continuous_toFun := ComplexPoint.continuous_affineAlgebraHom_apply _ Polynomial.X
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_pi fun q => ?_)
    simpa using q.continuous

def a3b4a_lineHomeomorph : a3b4_an (a3b2_lineToBase ℂ) ≃ₜ ℂ :=
  (ComplexPoint.affineSpecHomeomorph (Polynomial ℂ)).trans a3b4a_polyAlgHomHomeomorph

theorem a3b4a_lineHomeomorph_apply (z : a3b4_an (a3b2_lineToBase ℂ)) :
    a3b4a_lineHomeomorph z = a3b4a_lineCoord z :=
  ComplexPoint.affineSpecEquiv_apply _ z _

abbrev a3b4a_overStr {V : Scheme.{0}} (f : V ⟶ Spec (CommRingCat.of ℂ)) :
    Over.mk f ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) :=
  Over.homMk f (Category.comp_id f)

def a3b4a_overPullbackIso {M V L : Scheme.{0}} {a : M ⟶ V} {b : M ⟶ L}
    {f : V ⟶ Spec (CommRingCat.of ℂ)} {g : L ⟶ Spec (CommRingCat.of ℂ)}
    (hP : IsPullback a b f g) :
    Over.mk (a ≫ f) ≅ pullback (a3b4a_overStr f) (a3b4a_overStr g) where
  hom := pullback.lift (Over.homMk a rfl) (Over.homMk b hP.w.symm) (by
    ext; simp [hP.w])
  inv := Over.homMk (hP.lift (pullback.fst (a3b4a_overStr f) (a3b4a_overStr g)).left
      (pullback.snd (a3b4a_overStr f) (a3b4a_overStr g)).left (by
      have := congrArg CommaMorphism.left
        (pullback.condition (f := a3b4a_overStr f) (g := a3b4a_overStr g))
      simpa using this)) (by
      change _ ≫ a ≫ f = _
      rw [IsPullback.lift_fst_assoc]
      exact Over.w (pullback.fst _ _))
  hom_inv_id := by
    ext1
    apply hP.hom_ext
    · simp only [Over.comp_left, Over.homMk_left, Category.assoc, IsPullback.lift_fst,
        Over.id_left, Category.id_comp]
      rw [← Over.comp_left, pullback.lift_fst]
      rfl
    · simp only [Over.comp_left, Over.homMk_left, Category.assoc, IsPullback.lift_snd,
        Over.id_left, Category.id_comp]
      rw [← Over.comp_left, pullback.lift_snd]
      rfl
  inv_hom_id := by
    apply pullback.hom_ext
    · ext1
      simp only [Category.assoc, pullback.lift_fst, Over.comp_left, Over.homMk_left,
        IsPullback.lift_fst, Category.id_comp]
    · ext1
      simp only [Category.assoc, pullback.lift_snd, Over.comp_left, Over.homMk_left,
        IsPullback.lift_snd, Category.id_comp]

theorem a3b4a_isHomeomorph_pair {M V L : Scheme.{0}} {a : M ⟶ V} {b : M ⟶ L}
    {f : V ⟶ Spec (CommRingCat.of ℂ)} {g : L ⟶ Spec (CommRingCat.of ℂ)}
    [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (hP : IsPullback a b f g) (hb : b ≫ g = a ≫ f) :
    IsHomeomorph (fun z : a3b4_an (a ≫ f) =>
      (a3b4_anMap (q' := f) a rfl z, a3b4_anMap (q' := g) b hb z)) := by
  have : LocallyOfFiniteType (Over.mk f).hom := ‹LocallyOfFiniteType f›
  have : LocallyOfFiniteType (Over.mk g).hom := ‹LocallyOfFiniteType g›
  have : LocallyOfFiniteType (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).hom :=
    (inferInstance : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))))
  have hemb := HodgeLean.Foundations.Analytic.f4_pullbackPair_isEmbedding (a3b4a_overStr f) (a3b4a_overStr g)
  have heq : (fun z : a3b4_an (a ≫ f) =>
      (a3b4_anMap (q' := f) a rfl z, a3b4_anMap (q' := g) b hb z)) =
      HodgeLean.Foundations.Analytic.f4_pullbackPair (a3b4a_overStr f) (a3b4a_overStr g) ∘ Point.isoMapHomeomorph (a3b4a_overPullbackIso hP) := by
    funext z
    simp only [Function.comp_apply, Point.isoMapHomeomorph_apply, HodgeLean.Foundations.Analytic.f4_pullbackPair,
      ← Point.map_comp_apply]
    refine Prod.ext ?_ ?_
    · change Point.map _ z = Point.map _ z
      congr 1
      exact (pullback.lift_fst _ _ _).symm
    · change Point.map _ z = Point.map _ z
      congr 1
      exact (pullback.lift_snd _ _ _).symm
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hemb.comp (Point.isoMapHomeomorph (a3b4a_overPullbackIso hP)).isEmbedding
  · rintro ⟨x, y⟩
    refine ⟨Over.homMk (hP.lift x.left y.left (by
      have hx := Over.w x
      have hy := Over.w y
      simp only [Over.mk_hom] at hx hy
      rw [hx, hy])) (by
        change _ ≫ a ≫ f = _
        rw [IsPullback.lift_fst_assoc]
        exact Over.w x), ?_⟩
    refine Prod.ext ?_ ?_
    · ext1
      simp [a3b4_anMap, Point.continuousMap, Point.map]
    · ext1
      simp [a3b4_anMap, Point.continuousMap, Point.map]

theorem a3b4a_isHomeomorph_pair' {M V L : Scheme.{0}} {a : M ⟶ V} {b : M ⟶ L}
    {f : V ⟶ Spec (CommRingCat.of ℂ)} {g : L ⟶ Spec (CommRingCat.of ℂ)}
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] {q : M ⟶ Spec (CommRingCat.of ℂ)}
    (hP : IsPullback a b f g) (ha : a ≫ f = q) (hb : b ≫ g = q) :
    IsHomeomorph (fun z : a3b4_an q =>
      (a3b4_anMap (q' := f) a ha z, a3b4_anMap (q' := g) b hb z)) := by
  subst ha
  exact a3b4a_isHomeomorph_pair hP hb

end Points

instance a3b4a_lineToBase_locallyOfFiniteType : LocallyOfFiniteType (a3b2_lineToBase ℂ) := by
  rw [a3b2_lineToBase, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap ℂ (Polynomial ℂ)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

theorem a3b4a_centreFamily_isHomeomorph
    {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of ℂ)} [LocallyOfFiniteType p]
    (I : X.IdealSheafData)
    (DI : A3b2Deformation ℂ I.subscheme (I.subschemeι ≫ p) (I.comap I.subschemeι)) :
    IsHomeomorph (fun z : a3b4_an (DI.toX ≫ I.subschemeι ≫ p) =>
      (a3b4_anMap (q' := I.subschemeι ≫ p) DI.toX rfl z,
        a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm z))) := by
  have hP : IsPullback DI.toX DI.toLine (I.subschemeι ≫ p) (a3b2_lineToBase ℂ) :=
    a3b4a_isPullback_of_affineOpens _ _ _ _ DI.w (a3b4a_centreFamily_isPullback_chart I DI)
  have h := a3b4a_isHomeomorph_pair hP DI.w.symm
  have h2 := ((Homeomorph.refl (a3b4_an (I.subschemeι ≫ p))).prodCongr
    a3b4a_lineHomeomorph).isHomeomorph.comp h
  convert h2 using 1
  funext z
  simp only [Function.comp_apply]
  refine Prod.ext rfl ?_
  exact (a3b4a_lineHomeomorph_apply _).symm

end HodgeLean.Adapters
