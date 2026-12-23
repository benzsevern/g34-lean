module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentPointZero

/-! # Differentials at the identity through the chosen tangent points

For a group object `Y` over a field and an endomorphism `h` fixing the identity, composing
dual-number points at the identity with `h` and reading them back through `tangentPoint`
gives a linear endomorphism of the Lie space. Linearity and the sum formula for the
pointwise product use only the naturality clause of the FLT port's tangent-point
equivalence, applied to the coefficient modules `k` and `k × k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian
open scoped MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Tangent

open AbelianDeformPolarisation (Lie tangentPoint identityStalkAlgebra)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

/-- The relative group law of a group object over the spectrum of a field.
Source: FLT port at 6e837e75, `GoodReductionJacobian.relativeGroupLawOfGrpObj`. -/
abbrev groupLaw (Y : Over B) [GrpObj Y] : RelativeGroupLaw k Y.hom :=
  @relativeGroupLawOfGrpObj k _ _ Y.hom ‹GrpObj Y›


/-- The identity point of the group law is the unit of the group object.
Source: FLT port at 6e837e75, `overHomToSchemeHomOver_coe`. -/
private theorem one_val (Y : Over B) [GrpObj Y] : ((groupLaw Y).one (𝟙 B)).val = (1 : Over.mk (𝟙 B) ⟶ Y).left :=
  NeronModelInfra.overHomToSchemeHomOver_coe _

/-- A dual-number point at the identity as a morphism over the base field.
Source: FLT port at 6e837e75, `TangentPoints` (`Def_AlgebraicGeometry_SquareZeroDeformation`). -/
private abbrev tangentHom {Y : Over B} [GrpObj Y] {V : Type u} [AddCommGroup V] [Module k V]
    [Module kᵐᵒᵖ V] [IsCentralScalar k V] (t : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (V)) :
    Over.mk (SquareZero.toBase k V) ⟶ Y :=
  Over.homMk t.1 t.2.1

/-- The map of dual-number spectra induced by a linear map, over the base field.
Source: FLT port at 6e837e75, `SquareZero.specMap_toBase`. -/
private abbrev specHom {V W : Type u} [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V]
    [IsCentralScalar k V] [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W]
    (φ : V →ₗ[k] W) : Over.mk (SquareZero.toBase k W) ⟶ Over.mk (SquareZero.toBase k V) :=
  Over.homMk (SquareZero.specMap k φ) (SquareZero.specMap_toBase k φ)

section Points

variable {V W W' : Type u} [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
  [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W]
  [AddCommGroup W'] [Module k W'] [Module kᵐᵒᵖ W'] [IsCentralScalar k W']

/-- Source: FLT port at 6e837e75, `TangentPoints.map_coe`. -/
private theorem specHom_comp_tangentHom {Y : Over B} [GrpObj Y] (φ : V →ₗ[k] W) (t : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (V)) :
    specHom φ ≫ tangentHom (Y := Y) t = tangentHom (Y := Y) (t.map φ) :=
  Over.OverMorphism.ext rfl

/-- Source: FLT port at 6e837e75, `SquareZero.specMap_comp`. -/
private theorem map_map {Y : Over B} [GrpObj Y] (φ : V →ₗ[k] W) (ψ : W →ₗ[k] W') (t : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (V)) :
    (t.map φ).map ψ = t.map (ψ ∘ₗ φ) := by
  apply TangentPoints.ext
  rw [TangentPoints.map_coe, TangentPoints.map_coe, TangentPoints.map_coe,
    SquareZero.specMap_comp, Category.assoc]

/-- Source: FLT port at 6e837e75, `SquareZero.specMap_id`. -/
private theorem map_id {Y : Over B} [GrpObj Y] (t : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (V)) : t.map LinearMap.id = t := by
  apply TangentPoints.ext
  rw [TangentPoints.map_coe, SquareZero.specMap_id, Category.id_comp]

/-- The zero map sends every dual-number point at the identity to the unit.
Source: `AbelianDeformTangentPointZero.specMap_zero_eq`. -/
private theorem tangentHom_map_zero {Y : Over B} [GrpObj Y] (t : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (V)) :
    tangentHom (Y := Y) (t.map (0 : V →ₗ[k] W)) = 1 := by
  let tb : Over.mk (SquareZero.toBase k W) ⟶ Over.mk (𝟙 B) :=
    Over.homMk (SquareZero.toBase k W) (Category.comp_id _)
  rw [← MonObj.comp_one tb]
  apply Over.OverMorphism.ext
  change SquareZero.specMap k 0 ≫ t.1 = SquareZero.toBase k W ≫ (1 : Over.mk (𝟙 B) ⟶ Y).left
  rw [AbelianDeformTangentPointZero.specMap_zero_eq, Category.assoc, t.2.2, one_val]

/-- At the base point every dual-number point at the identity is the unit.
Source: FLT port at 6e837e75, `TangentPoints` (base-point condition). -/
private theorem basePoint_comp_tangentHom {Y : Over B} [GrpObj Y] (t : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (V)) :
    (Over.homMk (SquareZero.basePoint k V) (SquareZero.basePoint_toBase k V) :
      Over.mk (𝟙 B) ⟶ Over.mk (SquareZero.toBase k V)) ≫ tangentHom (Y := Y) t = 1 := by
  apply Over.OverMorphism.ext
  change SquareZero.basePoint k V ≫ t.1 = (1 : Over.mk (𝟙 B) ⟶ Y).left
  rw [t.2.2, one_val]

end Points

section Naturality


/-- Reading back a pushed-forward point is post-composition with the linear map.
Source: FLT port at 6e837e75, naturality clause of
`Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`. -/
private theorem tangentPoint_symm_map (Y : Over B) [GrpObj Y] (φ : k →ₗ[k] k) (t : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (k)) :
    (tangentPoint Y (groupLaw Y)).symm (t.map φ) = φ ∘ₗ (tangentPoint Y (groupLaw Y)).symm t := by
  let _ := identityStalkAlgebra Y (groupLaw Y)
  have hspec := Classical.choose_spec
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace Y.hom ((groupLaw Y).one (𝟙 B)).val ((groupLaw Y).one (𝟙 B)).2)
  set gam := Classical.choose
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace Y.hom ((groupLaw Y).one (𝟙 B)).val ((groupLaw Y).one (𝟙 B)).2)
  have hp : ∀ s, (tangentPoint Y (groupLaw Y)).symm s = gam k s := fun _ => rfl
  rw [hp, hp, hspec]

/-- On points with coefficients in `k × k` the sum map reads back as the sum.
Source: FLT port at 6e837e75, naturality clause of
`Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace` for `fst`, `snd` and `fst + snd`. -/
private theorem tangentPoint_symm_map_add (Y : Over B) [GrpObj Y] (s : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (k × k)) :
    (tangentPoint Y (groupLaw Y)).symm (s.map (LinearMap.fst k k k + LinearMap.snd k k k)) =
      (tangentPoint Y (groupLaw Y)).symm (s.map (LinearMap.fst k k k)) +
        (tangentPoint Y (groupLaw Y)).symm (s.map (LinearMap.snd k k k)) := by
  let _ := identityStalkAlgebra Y (groupLaw Y)
  have hspec := Classical.choose_spec
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace Y.hom ((groupLaw Y).one (𝟙 B)).val ((groupLaw Y).one (𝟙 B)).2)
  set gam := Classical.choose
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace Y.hom ((groupLaw Y).one (𝟙 B)).val ((groupLaw Y).one (𝟙 B)).2)
  have hp : ∀ s, (tangentPoint Y (groupLaw Y)).symm s = gam k s := fun _ => rfl
  rw [hp, hp, hp, hspec, hspec, hspec, LinearMap.add_comp]

/-- Two Lie vectors are the two projections of one point with coefficients in `k × k`.
Source: FLT port at 6e837e75, `Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`
(bijectivity and naturality). -/
private theorem exists_tangentPoints_prod (Y : Over B) [GrpObj Y] (v w : Lie Y (groupLaw Y)) :
    ∃ s : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (k × k), s.map (LinearMap.fst k k k) = tangentPoint Y (groupLaw Y) v ∧
      s.map (LinearMap.snd k k k) = tangentPoint Y (groupLaw Y) w := by
  let _ := identityStalkAlgebra Y (groupLaw Y)
  have hspec := Classical.choose_spec
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace Y.hom ((groupLaw Y).one (𝟙 B)).val ((groupLaw Y).one (𝟙 B)).2)
  set gam := Classical.choose
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace Y.hom ((groupLaw Y).one (𝟙 B)).val ((groupLaw Y).one (𝟙 B)).2)
  have hp : ∀ s, (tangentPoint Y (groupLaw Y)).symm s = gam k s := fun _ => rfl
  refine ⟨(gam (k × k)).symm (v.prod w), ?_, ?_⟩ <;>
    apply (tangentPoint Y (groupLaw Y)).symm.injective <;>
    rw [hp, hp, hspec, Equiv.apply_symm_apply]
  · exact (LinearMap.fst_prod v w).trans ((gam k).apply_symm_apply v).symm
  · exact (LinearMap.snd_prod v w).trans ((gam k).apply_symm_apply w).symm

end Naturality

section Differential


/-- Composition of a dual-number point at the identity with an endomorphism fixing the
identity.
Source: FLT port at 6e837e75, `TangentPoints` (`Def_AlgebraicGeometry_SquareZeroDeformation`). -/
def tangentImage {Y : Over B} [GrpObj Y] {V : Type u} [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V]
    [IsCentralScalar k V] (h : Y ⟶ Y) (hh : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ h = 1)
    (t : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (V)) : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (V) :=
  ⟨t.1 ≫ h.left, by rw [Category.assoc, Over.w h, t.2.1], by
    rw [← Category.assoc, t.2.2, one_val]
    exact congrArg CommaMorphism.left hh⟩

/-- Source: FLT port at 6e837e75, `TangentPoints.map_coe`. -/
private theorem map_tangentImage {Y : Over B} [GrpObj Y] {V W : Type u} [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V]
    [IsCentralScalar k V] [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W]
    (h : Y ⟶ Y) (hh : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ h = 1) (φ : V →ₗ[k] W) (t : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (V)) :
    (tangentImage h hh t).map φ = tangentImage h hh (t.map φ) := by
  apply TangentPoints.ext
  change SquareZero.specMap k φ ≫ t.1 ≫ h.left = (SquareZero.specMap k φ ≫ t.1) ≫ h.left
  rw [Category.assoc]

/-- The differential at the identity of an endomorphism fixing the identity, read through
the chosen tangent points.
Source: G34 v1.5 §2.1 (closed-fibre tangent, checked against source); FLT port at 6e837e75,
`Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace` (naturality gives linearity). -/
def tangentDifferential {Y : Over B} [GrpObj Y] (h : Y ⟶ Y) (hh : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ h = 1) :
    Lie Y (groupLaw Y) →ₗ[k] Lie Y (groupLaw Y) where
  toFun v := (tangentPoint Y (groupLaw Y)).symm (tangentImage h hh (tangentPoint Y (groupLaw Y) v))
  map_add' v w := by
    beta_reduce
    obtain ⟨s, hs₁, hs₂⟩ := exists_tangentPoints_prod Y v w
    have hsum : tangentPoint Y (groupLaw Y) (v + w) =
        s.map (LinearMap.fst k k k + LinearMap.snd k k k) := by
      apply (tangentPoint Y (groupLaw Y)).symm.injective
      rw [Equiv.symm_apply_apply, tangentPoint_symm_map_add, hs₁, hs₂, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
    rw [hsum, ← map_tangentImage, tangentPoint_symm_map_add, map_tangentImage, map_tangentImage,
      hs₁, hs₂]
  map_smul' c v := by
    beta_reduce
    letI := identityStalkAlgebra Y (groupLaw Y)
    have hc : tangentPoint Y (groupLaw Y) (c • v) =
        (tangentPoint Y (groupLaw Y) v).map (c • LinearMap.id) := by
      apply (tangentPoint Y (groupLaw Y)).symm.injective
      rw [Equiv.symm_apply_apply, tangentPoint_symm_map, Equiv.symm_apply_apply]
      rw [LinearMap.smul_comp, LinearMap.id_comp]
    rw [hc, ← map_tangentImage, tangentPoint_symm_map, RingHom.id_apply]
    rw [LinearMap.smul_comp, LinearMap.id_comp]

/-- The chosen tangent point of the differential is the composite point.
Source: FLT port at 6e837e75, `Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`
(the chosen tangent points form an equivalence) and `TangentPoints.ext`; Hartshorne,
*Algebraic Geometry* (1977), Exercise II.2.8 (tangent vectors as dual-number points,
citation not checked against the text). -/
theorem tangentPoint_tangentDifferential {Y : Over B} [GrpObj Y] (h : Y ⟶ Y) (hh : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ h = 1)
    (v : Lie Y (groupLaw Y)) :
    (tangentPoint Y (groupLaw Y) (tangentDifferential h hh v)).1 =
      (tangentPoint Y (groupLaw Y) v).1 ≫ h.left := by
  change (tangentPoint Y (groupLaw Y) ((tangentPoint Y (groupLaw Y)).symm
    (tangentImage h hh (tangentPoint Y (groupLaw Y) v)))).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The differential depends only on the endomorphism.
Source: FLT port at 6e837e75, `Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`
(the chosen tangent points form an equivalence) and `TangentPoints.ext`; Hartshorne,
*Algebraic Geometry* (1977), Exercise II.2.8 (tangent vectors as dual-number points,
citation not checked against the text). -/
theorem tangentDifferential_congr {Y : Over B} [GrpObj Y] {h h' : Y ⟶ Y} (hh : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ h = 1)
    (hh' : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ h' = 1) (e : h = h') :
    tangentDifferential h hh = tangentDifferential h' hh' := by
  subst e
  rfl

/-- The identity has the identity differential.
Source: FLT port at 6e837e75, `Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`
(the chosen tangent points form an equivalence) and `TangentPoints.ext`; Hartshorne,
*Algebraic Geometry* (1977), Exercise II.2.8 (tangent vectors as dual-number points,
citation not checked against the text). -/
theorem tangentDifferential_id {Y : Over B} [GrpObj Y] :
    tangentDifferential (𝟙 Y) (Category.comp_id _) = LinearMap.id := by
  ext v : 1
  apply (tangentPoint Y (groupLaw Y)).injective
  apply TangentPoints.ext
  rw [tangentPoint_tangentDifferential]
  exact Category.comp_id _

/-- Differentials compose covariantly.
Source: FLT port at 6e837e75, `Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`
(the chosen tangent points form an equivalence) and `TangentPoints.ext`; Hartshorne,
*Algebraic Geometry* (1977), Exercise II.2.8 (tangent vectors as dual-number points,
citation not checked against the text). -/
theorem tangentDifferential_comp {Y : Over B} [GrpObj Y] {h h' : Y ⟶ Y} (hh : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ h = 1)
    (hh' : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ h' = 1) :
    tangentDifferential (h ≫ h') (by rw [← Category.assoc, hh, hh']) =
      tangentDifferential h' hh' ∘ₗ tangentDifferential h hh := by
  ext v : 1
  apply (tangentPoint Y (groupLaw Y)).injective
  apply TangentPoints.ext
  rw [LinearMap.comp_apply, tangentPoint_tangentDifferential, tangentPoint_tangentDifferential,
    tangentPoint_tangentDifferential, Over.comp_left, Category.assoc]

/-- The pointwise product of two dual-number points at the identity reads back as the sum.
Source: FLT port at 6e837e75, naturality clause of
`Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace` on `k × k`, and the unit law of
the group object. -/
private theorem tangentPoint_add_val {Y : Over B} [GrpObj Y] (v w : Lie Y (groupLaw Y)) :
    (tangentPoint Y (groupLaw Y) (v + w)).1 = (tangentHom (tangentPoint Y (groupLaw Y) v) * tangentHom (tangentPoint Y (groupLaw Y) w)).left := by
  have hP (φ : k × k →ₗ[k] k) :
      specHom φ ≫ (tangentHom ((tangentPoint Y (groupLaw Y) v).map (LinearMap.inl k k k)) *
        tangentHom ((tangentPoint Y (groupLaw Y) w).map (LinearMap.inr k k k))) =
      tangentHom ((tangentPoint Y (groupLaw Y) v).map (φ ∘ₗ LinearMap.inl k k k)) *
        tangentHom ((tangentPoint Y (groupLaw Y) w).map (φ ∘ₗ LinearMap.inr k k k)) := by
    rw [MonObj.comp_mul, specHom_comp_tangentHom, specHom_comp_tangentHom, map_map, map_map]
  have hbase : (Over.homMk (SquareZero.basePoint k (k × k)) (SquareZero.basePoint_toBase k _) :
      Over.mk (𝟙 B) ⟶ Over.mk (SquareZero.toBase k (k × k))) ≫
        (tangentHom ((tangentPoint Y (groupLaw Y) v).map (LinearMap.inl k k k)) *
          tangentHom ((tangentPoint Y (groupLaw Y) w).map (LinearMap.inr k k k))) = 1 := by
    rw [MonObj.comp_mul, basePoint_comp_tangentHom, basePoint_comp_tangentHom, mul_one]
  let P : TangentPoints Y.hom ((groupLaw Y).one (𝟙 B)).val (k × k) := ⟨(tangentHom ((tangentPoint Y (groupLaw Y) v).map (LinearMap.inl k k k)) *
      tangentHom ((tangentPoint Y (groupLaw Y) w).map (LinearMap.inr k k k))).left, Over.w _,
    (congrArg CommaMorphism.left hbase).trans (one_val Y).symm⟩
  have hmap (φ : k × k →ₗ[k] k) : (P.map φ).1 =
      (specHom φ ≫ (tangentHom ((tangentPoint Y (groupLaw Y) v).map (LinearMap.inl k k k)) *
        tangentHom ((tangentPoint Y (groupLaw Y) w).map (LinearMap.inr k k k)))).left := rfl
  have hfst : P.map (LinearMap.fst k k k) = tangentPoint Y (groupLaw Y) v := by
    apply TangentPoints.ext
    rw [hmap, hP,
      show LinearMap.fst k k k ∘ₗ LinearMap.inl k k k = LinearMap.id from LinearMap.fst_comp_inl k k k,
      show LinearMap.fst k k k ∘ₗ LinearMap.inr k k k = 0 from LinearMap.ext fun _ => rfl, map_id,
      tangentHom_map_zero, mul_one]
    rfl
  have hsnd : P.map (LinearMap.snd k k k) = tangentPoint Y (groupLaw Y) w := by
    apply TangentPoints.ext
    rw [hmap, hP,
      show LinearMap.snd k k k ∘ₗ LinearMap.inr k k k = LinearMap.id from LinearMap.snd_comp_inr k k k,
      show LinearMap.snd k k k ∘ₗ LinearMap.inl k k k = 0 from LinearMap.ext fun _ => rfl, map_id,
      tangentHom_map_zero, one_mul]
    rfl
  have hsum : P.map (LinearMap.fst k k k + LinearMap.snd k k k) = tangentPoint Y (groupLaw Y) (v + w) := by
    apply (tangentPoint Y (groupLaw Y)).symm.injective
    rw [tangentPoint_symm_map_add, hfst, hsnd, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  rw [← hsum, hmap, hP,
    show (LinearMap.fst k k k + LinearMap.snd k k k) ∘ₗ LinearMap.inl k k k = LinearMap.id from
      LinearMap.ext fun x => by simp,
    show (LinearMap.fst k k k + LinearMap.snd k k k) ∘ₗ LinearMap.inr k k k = LinearMap.id from
      LinearMap.ext fun x => by simp, map_id, map_id]

/-- The differential of a pointwise product is the sum of the differentials.
Source: `tangentPoint_add_val` and `MonObj.comp_mul` (Mathlib). -/
theorem tangentDifferential_mul {Y : Over B} [GrpObj Y] {h h' : Y ⟶ Y} (hh : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ h = 1)
    (hh' : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ h' = 1) :
    tangentDifferential (h * h') (by rw [MonObj.comp_mul, hh, hh', mul_one]) =
      tangentDifferential h hh + tangentDifferential h' hh' := by
  ext v : 1
  apply (tangentPoint Y (groupLaw Y)).injective
  apply TangentPoints.ext
  rw [LinearMap.add_apply, tangentPoint_add_val]
  have e₁ : tangentHom (tangentPoint Y (groupLaw Y) (tangentDifferential h hh v)) =
      tangentHom (tangentPoint Y (groupLaw Y) v) ≫ h :=
    Over.OverMorphism.ext (tangentPoint_tangentDifferential h hh v)
  have e₂ : tangentHom (tangentPoint Y (groupLaw Y) (tangentDifferential h' hh' v)) =
      tangentHom (tangentPoint Y (groupLaw Y) v) ≫ h' :=
    Over.OverMorphism.ext (tangentPoint_tangentDifferential h' hh' v)
  rw [e₁, e₂, ← MonObj.comp_mul, tangentPoint_tangentDifferential]
  rfl

end Differential


/-- The constant unit endomorphism has zero differential.
Source: FLT port at 6e837e75, naturality clause of
`Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace` for the zero map, and
`AbelianDeformTangentPointZero.specMap_zero_eq`. -/
theorem tangentDifferential_one {Y : Over B} [GrpObj Y] :
    tangentDifferential (1 : Y ⟶ Y) (MonObj.comp_one _) = 0 := by
  ext v : 1
  apply (tangentPoint Y (groupLaw Y)).injective
  apply TangentPoints.ext
  rw [tangentPoint_tangentDifferential, LinearMap.zero_apply]
  have h0 : tangentPoint Y (groupLaw Y) 0 =
      (tangentPoint Y (groupLaw Y) v).map (0 : k →ₗ[k] k) := by
    letI := identityStalkAlgebra Y (groupLaw Y)
    apply (tangentPoint Y (groupLaw Y)).symm.injective
    rw [Equiv.symm_apply_apply, tangentPoint_symm_map, LinearMap.zero_comp]
  rw [h0]
  change (tangentHom (Y := Y) (tangentPoint Y (groupLaw Y) v) ≫ (1 : Y ⟶ Y)).left =
    (tangentHom (Y := Y) ((tangentPoint Y (groupLaw Y) v).map (0 : k →ₗ[k] k))).left
  rw [MonObj.comp_one, tangentHom_map_zero]

/-- Inversion has differential `-1`.
Source: `tangentDifferential_mul` and `tangentDifferential_one`, applied to
`(𝟙 Y)⁻¹ * 𝟙 Y = 1`; Mumford, *Abelian Varieties* (1970), §4 (the differential of
inversion at the identity is `-1`, citation not checked against the text). -/
theorem tangentDifferential_inv {Y : Over B} [GrpObj Y] :
    tangentDifferential (𝟙 Y)⁻¹ (by rw [GrpObj.comp_inv, Category.comp_id, inv_one]) =
      -LinearMap.id := by
  have hinv : (1 : Over.mk (𝟙 B) ⟶ Y) ≫ (𝟙 Y)⁻¹ = 1 := by
    rw [GrpObj.comp_inv, Category.comp_id, inv_one]
  have h := tangentDifferential_mul hinv (Category.comp_id (1 : Over.mk (𝟙 B) ⟶ Y))
  have h1 := (tangentDifferential_congr _ (MonObj.comp_one _) (inv_mul_cancel (𝟙 Y))).symm.trans h
  rw [tangentDifferential_one, tangentDifferential_id] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

#print axioms one_val
#print axioms specHom_comp_tangentHom
#print axioms map_map
#print axioms map_id
#print axioms tangentHom_map_zero
#print axioms basePoint_comp_tangentHom
#print axioms tangentPoint_symm_map
#print axioms tangentPoint_symm_map_add
#print axioms exists_tangentPoints_prod
#print axioms tangentImage
#print axioms map_tangentImage
#print axioms tangentDifferential
#print axioms tangentPoint_tangentDifferential
#print axioms tangentDifferential_congr
#print axioms tangentDifferential_id
#print axioms tangentDifferential_comp
#print axioms tangentPoint_add_val
#print axioms tangentDifferential_mul

#print axioms tangentDifferential_one
#print axioms tangentDifferential_inv

end HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Tangent
