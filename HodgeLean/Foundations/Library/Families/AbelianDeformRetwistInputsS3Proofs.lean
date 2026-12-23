module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Hom_isAffineOpen_preimage_and_isPushout_of_isPullback
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Tangent
import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawBaseChange

/-! # The complex closed fibre of the retwist input S3

The closed fibre of an abelian scheme along `Spec ρ`, for `ρ : R →+* ℂ`, carries the
base-changed group law, the base-changed generator, the preimage cover, a common
refinement with chart pullbacks of the generator and the identity, the degree-one
pullback operator of the generator, and the differential of the generator at the
identity. The addition square is the naturality of the group law. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs

open AbelianDeformCohomology (CechPullback structureCech cechPullbackOfCharts
  exists_orderedAffineCover_subordinate orderedAffineCover_chart_at)
open AbelianDeformTwistHandoff (TwistClosedFibre)
open AbelianDeformPolarisation (Lie tangentPoint)
open AbelianDeformGeneratorUnit7Tangent (tangentDifferential tangentPoint_tangentDifferential)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

/-- A group-object endomorphism of the group law is multiplicative and fixes the unit on
points over every base.
Source: FLT port at 6e837e75, `RelativeGroupLaw.overHomToSchemeHomOver_mul` and
`overHomToSchemeHomOver_one`; Mathlib `MonObj.mul_comp`, `MonObj.one_comp`. -/
private theorem s3_pointwise_of_isMonHom {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) (h : Over.mk f ⟶ Over.mk f)
    (hh : letI := G.grpObjOverMk; IsMonHom h) :
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      (G.mul t x y).1 ≫ h.left =
        (G.mul t (NeronModelInfra.schemeHomOverComp x (overHomToSchemeHomOver h))
          (NeronModelInfra.schemeHomOverComp y (overHomToSchemeHomOver h))).1) ∧
    ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)), (G.one t).1 ≫ h.left = (G.one t).1 := by
  let _ := G.grpObjOverMk
  have : IsMonHom h := hh
  refine ⟨fun {T} t x y => ?_, fun {T} t => ?_⟩
  · have e₁ := congrArg Subtype.val
      (G.overHomToSchemeHomOver_mul t (schemeHomOverToOverHom x) (schemeHomOverToOverHom y))
    have e₂ := congrArg Subtype.val
      (G.overHomToSchemeHomOver_mul t (schemeHomOverToOverHom x ≫ h) (schemeHomOverToOverHom y ≫ h))
    rw [overHomToSchemeHomOver_schemeHomOverToOverHom,
      overHomToSchemeHomOver_schemeHomOverToOverHom] at e₁
    have key := MonObj.mul_comp (schemeHomOverToOverHom x) (schemeHomOverToOverHom y) h
    calc (G.mul t x y).1 ≫ h.left
        = (overHomToSchemeHomOver (schemeHomOverToOverHom x * schemeHomOverToOverHom y)).1 ≫
            h.left := by rw [e₁]
      _ = (overHomToSchemeHomOver
            ((schemeHomOverToOverHom x * schemeHomOverToOverHom y) ≫ h)).1 := rfl
      _ = (overHomToSchemeHomOver
            ((schemeHomOverToOverHom x ≫ h) * (schemeHomOverToOverHom y ≫ h))).1 := by rw [key]
      _ = _ := e₂
  · have e := congrArg Subtype.val (G.overHomToSchemeHomOver_one t)
    have key := MonObj.one_comp (X := Over.mk t) h
    calc (G.one t).1 ≫ h.left
        = (overHomToSchemeHomOver (1 : Over.mk t ⟶ Over.mk f)).1 ≫ h.left := by rw [e]
      _ = (overHomToSchemeHomOver ((1 : Over.mk t ⟶ Over.mk f) ≫ h)).1 := rfl
      _ = (G.one t).1 := by rw [key, e]

/-- An endomorphism that is multiplicative and fixes the unit on points over every base
is a group-object endomorphism of the group law.
Source: FLT port at 6e837e75, `RelativeGroupLaw.overHomToSchemeHomOver_mul`,
`overHomToSchemeHomOver_one` and `overHomToSchemeHomOver_injective`; Mathlib
`MonObj.mul_eq_mul`, `MonObj.one_eq_one`, `MonObj.comp_mul`. -/
private theorem s3_isMonHom_of_pointwise {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) (h : Over.mk f ⟶ Over.mk f)
    (hmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      (G.mul t x y).1 ≫ h.left =
        (G.mul t (NeronModelInfra.schemeHomOverComp x (overHomToSchemeHomOver h))
          (NeronModelInfra.schemeHomOverComp y (overHomToSchemeHomOver h))).1)
    (hone : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      (G.one t).1 ≫ h.left = (G.one t).1) :
    letI := G.grpObjOverMk; IsMonHom h := by
  let _ := G.grpObjOverMk
  have hmul' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (a b : Over.mk t ⟶ Over.mk f), (a * b) ≫ h = (a ≫ h) * (b ≫ h) := by
    intro T t a b
    apply overHomToSchemeHomOver_injective
    apply Subtype.ext
    have e₁ := congrArg Subtype.val (G.overHomToSchemeHomOver_mul t a b)
    have e₂ := congrArg Subtype.val (G.overHomToSchemeHomOver_mul t (a ≫ h) (b ≫ h))
    calc (overHomToSchemeHomOver ((a * b) ≫ h)).1
        = (overHomToSchemeHomOver (a * b)).1 ≫ h.left := rfl
      _ = (G.mul t (overHomToSchemeHomOver a) (overHomToSchemeHomOver b)).1 ≫ h.left := by
          rw [e₁]
      _ = _ := hmul t _ _
      _ = (overHomToSchemeHomOver ((a ≫ h) * (b ≫ h))).1 := e₂.symm
  have hone' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      (1 : Over.mk t ⟶ Over.mk f) ≫ h = 1 := by
    intro T t
    apply overHomToSchemeHomOver_injective
    apply Subtype.ext
    have e := congrArg Subtype.val (G.overHomToSchemeHomOver_one t)
    calc (overHomToSchemeHomOver ((1 : Over.mk t ⟶ Over.mk f) ≫ h)).1
        = (overHomToSchemeHomOver (1 : Over.mk t ⟶ Over.mk f)).1 ≫ h.left := rfl
      _ = (G.one t).1 ≫ h.left := by rw [e]
      _ = (G.one t).1 := hone t
      _ = _ := e.symm
  constructor
  · rw [MonObj.one_eq_one]
    exact hone' (MonoidalCategory.tensorUnit (Over (Spec (CommRingCat.of R)))).hom
  · rw [MonObj.mul_eq_mul, MonObj.comp_mul, CartesianMonoidalCategory.tensorHom_fst,
      CartesianMonoidalCategory.tensorHom_snd]
    exact hmul' (MonoidalCategory.tensorObj (Over.mk f) (Over.mk f)).hom _ _

/-- On a separated scheme over a field, an ordered affine cover and an endomorphism have
a common refinement carrying chart pullbacks of the endomorphism and of the identity, and a
degree-one operator that the identity refinement carries to the pullback.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD (checked against
source; Čech pullback and refinement), through `exists_isPullbackOperator`
(`AbelianDeformGeneratorUnit7Coherent`), `exists_orderedAffineCover_subordinate`
(`AbelianDeformCohomologyCechSupport`) and `cechPullbackOfCharts`
(`AbelianDeformCohomologyVanishingDefs`). -/
private theorem s3_exists_cechRefinement {k : Type u} [Field k]
    {Y : Over (Spec (CommRingCat.of k))} [IsSeparated Y.hom] (K : Y.left.OrderedAffineCover)
    (g : Y ⟶ Y) :
    ∃ (J : Y.left.OrderedAffineCover) (Pg : CechPullback g K J) (Pi : CechPullback (𝟙 Y) K J)
      (U : (structureCech Y K).homology 1 →ₗ[k] (structureCech Y K).homology 1),
      ∀ w, Pi.onH 1 (U w) = Pg.onH 1 w := by
  obtain ⟨T, hT⟩ := AbelianDeformGeneratorUnit7Coherent.exists_isPullbackOperator K g
  obtain ⟨J, hJ⟩ := exists_orderedAffineCover_subordinate K
    (fun p : K.ι × K.ι => K.U p.1 ⊓ g.left ⁻¹ᵁ K.U p.2) (by
      intro x
      obtain ⟨i, hi⟩ := orderedAffineCover_chart_at K x
      obtain ⟨i', hi'⟩ := orderedAffineCover_chart_at K (g.left x)
      exact ⟨(i, i'), TopologicalSpace.Opens.mem_inf.mpr ⟨hi, hi'⟩⟩)
  choose c hc using hJ
  let Pg : CechPullback g K J :=
    cechPullbackOfCharts g K J (fun i => (c i).2) fun i => (hc i).trans inf_le_right
  let Pi : CechPullback (𝟙 Y) K J :=
    cechPullbackOfCharts (𝟙 Y) K J (fun i => (c i).1) fun i => (hc i).trans inf_le_left
  exact ⟨J, Pg, Pi, T, fun w => (hT J Pg Pi w).symm⟩

theorem exists_twistClosedFibre_aux
    {R : Type} [CommRing R] (ρ : R →+* ℂ)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (j : Over.mk f ⟶ Over.mk f) (hj : letI := G.grpObjOverMk; IsMonHom j)
    (K : X.OrderedAffineCover) :
    ∃ P : TwistClosedFibre ρ f j.left K,
      (letI := P.group.grpObjOverMk; IsMonHom (Over.homMk P.generator.left (Over.w P.generator) :
          Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom)) ∧
      P.group.IsCommutative ∧
      pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
          σ[ρ] P.square.w.symm P.square.w.symm ≫ Polarisation.addMor f G =
        Polarisation.addMor P.fibre.hom P.group ≫ P.reduction := by
  have : IsProper f := hA.proper
  -- S3a: the base-changed group fibre and generator.
  have hjp := s3_pointwise_of_isMonHom G j hj
  let m : pullback f σ[ρ] ⟶ pullback f σ[ρ] :=
    pullback.map f σ[ρ] f σ[ρ] j.left (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id]; exact (Over.w j).symm)
      (by rw [Category.comp_id, Category.id_comp])
  have hm₁ : m ≫ pullback.fst f σ[ρ] = pullback.fst f σ[ρ] ≫ j.left := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd f σ[ρ] = pullback.snd f σ[ρ] :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  let gen : Over.mk (pullback.snd f σ[ρ]) ⟶ Over.mk (pullback.snd f σ[ρ]) := Over.homMk m hm₂
  have hpt : ∀ {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of ℂ)}
      (z : SchemeHomOver t (pullback.snd f σ[ρ])),
      RelativeGroupLaw.baseChangePointToBase σ[ρ]
          (NeronModelInfra.schemeHomOverComp z (overHomToSchemeHomOver gen)) =
        NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointToBase σ[ρ] z)
          (overHomToSchemeHomOver j) := by
    intro T t z
    apply Subtype.ext
    change (z.1 ≫ m) ≫ pullback.fst f σ[ρ] = (z.1 ≫ pullback.fst f σ[ρ]) ≫ j.left
    rw [Category.assoc, hm₁, Category.assoc]
  have hmulB : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ℂ))
      (x y : SchemeHomOver t (pullback.snd f σ[ρ])),
      ((G.baseChange σ[ρ]).mul t x y).1 ≫ gen.left =
        ((G.baseChange σ[ρ]).mul t
          (NeronModelInfra.schemeHomOverComp x (overHomToSchemeHomOver gen))
          (NeronModelInfra.schemeHomOverComp y (overHomToSchemeHomOver gen))).1 := by
    intro T t x y
    apply pullback.hom_ext
    · calc (((G.baseChange σ[ρ]).mul t x y).1 ≫ gen.left) ≫ pullback.fst f σ[ρ]
          = ((G.baseChange σ[ρ]).mul t x y).1 ≫ (m ≫ pullback.fst f σ[ρ]) :=
            Category.assoc _ _ _
        _ = (RelativeGroupLaw.baseChangePointToBase σ[ρ]
              ((G.baseChange σ[ρ]).mul t x y)).1 ≫ j.left := by
            rw [hm₁]; exact (Category.assoc _ _ _).symm
        _ = (G.mul _ (RelativeGroupLaw.baseChangePointToBase σ[ρ] x)
              (RelativeGroupLaw.baseChangePointToBase σ[ρ] y)).1 ≫ j.left := by
            rw [RelativeGroupLaw.baseChangePointToBase_mul]
        _ = (G.mul _ (NeronModelInfra.schemeHomOverComp
                (RelativeGroupLaw.baseChangePointToBase σ[ρ] x) (overHomToSchemeHomOver j))
              (NeronModelInfra.schemeHomOverComp
                (RelativeGroupLaw.baseChangePointToBase σ[ρ] y) (overHomToSchemeHomOver j))).1 :=
            hjp.1 _ _ _
        _ = (G.mul _ (RelativeGroupLaw.baseChangePointToBase σ[ρ]
                (NeronModelInfra.schemeHomOverComp x (overHomToSchemeHomOver gen)))
              (RelativeGroupLaw.baseChangePointToBase σ[ρ]
                (NeronModelInfra.schemeHomOverComp y (overHomToSchemeHomOver gen)))).1 := by
            rw [hpt, hpt]
        _ = (RelativeGroupLaw.baseChangePointToBase σ[ρ] ((G.baseChange σ[ρ]).mul t
              (NeronModelInfra.schemeHomOverComp x (overHomToSchemeHomOver gen))
              (NeronModelInfra.schemeHomOverComp y (overHomToSchemeHomOver gen)))).1 := by
            rw [RelativeGroupLaw.baseChangePointToBase_mul]
        _ = _ := rfl
    · rw [Category.assoc]
      change _ ≫ (m ≫ pullback.snd f σ[ρ]) = _
      rw [hm₂]
      exact ((G.baseChange σ[ρ]).mul t x y).2.trans ((G.baseChange σ[ρ]).mul t _ _).2.symm
  have honeB : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ℂ)),
      ((G.baseChange σ[ρ]).one t).1 ≫ gen.left = ((G.baseChange σ[ρ]).one t).1 := by
    intro T t
    apply pullback.hom_ext
    · calc (((G.baseChange σ[ρ]).one t).1 ≫ gen.left) ≫ pullback.fst f σ[ρ]
          = ((G.baseChange σ[ρ]).one t).1 ≫ (m ≫ pullback.fst f σ[ρ]) := Category.assoc _ _ _
        _ = (RelativeGroupLaw.baseChangePointToBase σ[ρ] ((G.baseChange σ[ρ]).one t)).1 ≫
              j.left := by
            rw [hm₁]; exact (Category.assoc _ _ _).symm
        _ = (G.one (t ≫ σ[ρ])).1 ≫ j.left := by rw [RelativeGroupLaw.baseChangePointToBase_one]
        _ = (G.one (t ≫ σ[ρ])).1 := hjp.2 _
        _ = (RelativeGroupLaw.baseChangePointToBase σ[ρ] ((G.baseChange σ[ρ]).one t)).1 := by
            rw [RelativeGroupLaw.baseChangePointToBase_one]
        _ = _ := rfl
    · rw [Category.assoc]
      change _ ≫ (m ≫ pullback.snd f σ[ρ]) = _
      rw [hm₂]
  let L : RelativeGroupLaw ℂ (pullback.snd f σ[ρ]) :=
    letI := (G.baseChange σ[ρ]).grpObjOverMk
    relativeGroupLawOfGrpObj ℂ (pullback.snd f σ[ρ])
  have hLmul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ℂ))
      (x y : SchemeHomOver t (pullback.snd f σ[ρ])),
      L.mul t x y = (G.baseChange σ[ρ]).mul t x y :=
    fun t x y => relativeGroupLawOfGrpObj_grpObjOverMk_mul (G.baseChange σ[ρ]) t x y
  have hLone : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ℂ)),
      L.one t = (G.baseChange σ[ρ]).one t :=
    fun t => relativeGroupLawOfGrpObj_grpObjOverMk_one (G.baseChange σ[ρ]) t
  have hMon : letI := L.grpObjOverMk; IsMonHom gen :=
    s3_isMonHom_of_pointwise L gen (fun t x y => by rw [hLmul, hLmul]; exact hmulB t x y)
      (fun t => by rw [hLone]; exact honeB t)
  have hcommL : L.IsCommutative := by
    intro T t x y
    rw [hLmul, hLmul]
    exact hcomm.baseChange σ[ρ] t x y
  -- S3b: the Čech refinement data on the preimage cover.
  have hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (pullback.fst f σ[ρ] ⁻¹ᵁ U) := by
    let _ : Algebra R ℂ := ρ.toAlgebra
    exact fun U hU => (Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback f
      (pullback.snd f σ[ρ]) (pullback.fst f σ[ρ]) (IsPullback.of_hasPullback f σ[ρ]) U hU).1
  let cov : (pullback f σ[ρ]).OrderedAffineCover :=
    { «ι» := K.ι
      instFintype := K.instFintype
      instLinearOrder := K.instLinearOrder
      U := fun i => pullback.fst f σ[ρ] ⁻¹ᵁ K.U i
      isAffineOpen := fun i => hAffine _ (K.isAffineOpen i)
      iSup_eq_top := (pullback.fst f σ[ρ]).iSup_preimage_eq_top K.iSup_eq_top }
  have : IsSeparated (Over.mk (pullback.snd f σ[ρ])).hom :=
    inferInstanceAs (IsSeparated (pullback.snd f σ[ρ]))
  obtain ⟨J, PG, PI, T, hT⟩ := s3_exists_cechRefinement (Y := Over.mk (pullback.snd f σ[ρ])) cov gen
  -- S3c: the differential of the generator at the identity.
  have hh : letI := (G.baseChange σ[ρ]).grpObjOverMk
      (1 : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Over.mk (pullback.snd f σ[ρ])) ≫ gen = 1 := by
    let _ := (G.baseChange σ[ρ]).grpObjOverMk
    have : IsMonHom gen := s3_isMonHom_of_pointwise (G.baseChange σ[ρ]) gen hmulB honeB
    exact MonObj.one_comp gen
  obtain ⟨D, hD⟩ : ∃ D : Lie (Over.mk (pullback.snd f σ[ρ])) L →ₗ[ℂ]
      Lie (Over.mk (pullback.snd f σ[ρ])) L,
      ∀ v, (tangentPoint (Over.mk (pullback.snd f σ[ρ])) L (D v)).val =
        (tangentPoint (Over.mk (pullback.snd f σ[ρ])) L v).val ≫ gen.left :=
    ⟨@tangentDifferential ℂ _ _ (G.baseChange σ[ρ]).grpObjOverMk gen hh,
      @tangentPoint_tangentDifferential ℂ _ _ (G.baseChange σ[ρ]).grpObjOverMk gen hh⟩
  -- The addition square.
  have hadd : pullback.map (pullback.snd f σ[ρ]) (pullback.snd f σ[ρ]) f f
      (pullback.fst f σ[ρ]) (pullback.fst f σ[ρ]) σ[ρ]
      (IsPullback.of_hasPullback f σ[ρ]).w.symm (IsPullback.of_hasPullback f σ[ρ]).w.symm ≫
        Polarisation.addMor f G =
      Polarisation.addMor (pullback.snd f σ[ρ]) L ≫ pullback.fst f σ[ρ] := by
    set pm := pullback.map (pullback.snd f σ[ρ]) (pullback.snd f σ[ρ]) f f
      (pullback.fst f σ[ρ]) (pullback.fst f σ[ρ]) σ[ρ]
      (IsPullback.of_hasPullback f σ[ρ]).w.symm (IsPullback.of_hasPullback f σ[ρ]).w.symm
    have h₁ : pm ≫ pullback.fst f f =
        pullback.fst (pullback.snd f σ[ρ]) (pullback.snd f σ[ρ]) ≫ pullback.fst f σ[ρ] :=
      pullback.lift_fst _ _ _
    have h₂ : pm ≫ pullback.snd f f =
        pullback.snd (pullback.snd f σ[ρ]) (pullback.snd f σ[ρ]) ≫ pullback.fst f σ[ρ] :=
      pullback.lift_snd _ _ _
    have hcongr : ∀ {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)}, t₁ = t₂ →
        ∀ (x₁ y₁ : SchemeHomOver t₁ f) (x₂ y₂ : SchemeHomOver t₂ f), x₁.1 = x₂.1 →
          y₁.1 = y₂.1 → (G.mul t₁ x₁ y₁).1 = (G.mul t₂ x₂ y₂).1 := by
      intro T t₁ t₂ ht x₁ y₁ x₂ y₂ hx hy
      subst ht
      rw [Subtype.ext hx, Subtype.ext hy]
    have ht : pm ≫ (pullback.fst f f ≫ f) =
        (pullback.fst (pullback.snd f σ[ρ]) (pullback.snd f σ[ρ]) ≫ pullback.snd f σ[ρ]) ≫
          σ[ρ] := by
      rw [← Category.assoc, h₁, Category.assoc, (IsPullback.of_hasPullback f σ[ρ]).w,
        Category.assoc]
    have hnat := congrArg Subtype.val (G.mul_natural (pullback.fst f f ≫ f)
      (pm ≫ (pullback.fst f f ≫ f)) pm rfl ⟨pullback.fst f f, rfl⟩
      ⟨pullback.snd f f, pullback.condition.symm⟩)
    let x₀ : SchemeHomOver
        (pullback.fst (pullback.snd f σ[ρ]) (pullback.snd f σ[ρ]) ≫ pullback.snd f σ[ρ])
        (pullback.snd f σ[ρ]) := ⟨pullback.fst _ _, rfl⟩
    let y₀ : SchemeHomOver
        (pullback.fst (pullback.snd f σ[ρ]) (pullback.snd f σ[ρ]) ≫ pullback.snd f σ[ρ])
        (pullback.snd f σ[ρ]) := ⟨pullback.snd _ _, pullback.condition.symm⟩
    have hb := congrArg Subtype.val
      (RelativeGroupLaw.baseChangePointToBase_mul σ[ρ] G _ x₀ y₀)
    have hl := congrArg (· ≫ pullback.fst f σ[ρ]) (congrArg Subtype.val (hLmul _ x₀ y₀))
    exact hnat.trans ((hcongr ht _ _ (RelativeGroupLaw.baseChangePointToBase σ[ρ] x₀)
      (RelativeGroupLaw.baseChangePointToBase σ[ρ] y₀) (by exact h₁) (by exact h₂)).trans
      (hb.symm.trans hl.symm))
  exact ⟨{ fibre := Over.mk (pullback.snd f σ[ρ])
           reduction := pullback.fst f σ[ρ]
           square := IsPullback.of_hasPullback f σ[ρ]
           cover := cov
           index := Equiv.refl K.ι
           preimage := fun _ => rfl
           group := L
           generator := gen
           reduces := hm₁
           refinement := J
           pullGenerator := PG
           pullIdentity := PI
           U := T
           U_on_refinement := hT
           D := D
           D_on_points := hD }, hMon, hcommL, hadd⟩

#print axioms exists_twistClosedFibre_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs
