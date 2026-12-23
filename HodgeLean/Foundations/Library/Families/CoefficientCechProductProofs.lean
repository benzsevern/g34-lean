/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: hironaka, https://github.com/resolutionorg/hironaka
Commit: 044d89c9455859446fc5e986667319f910e15f4b
File: Hironaka/Scheme/IdealSheaf/Derivative/BaseChange.lean
  Copyright (c) 2026 Resolution. All rights reserved.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.CoefficientCechProductDefs
import HodgeLean.Foundations.Library.Families.StructureCechProduct
import all HodgeLean.Foundations.Library.Families.StructureH1Kunneth
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1
import HodgeLean.Ported.Hironaka.Scheme.IdealSheaf.Derivative.BaseChange
import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.Families.StructureCechProduct

open WeilModuliSmallLiftAxisH1 (StructureH1 structureH1Pullback)

section AffineBaseChange

variable {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]
variable {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of D)}
variable {p : Y ⟶ X}

private noncomputable abbrev specBaseChange : Spec (.of D) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R D))

private theorem affineSectionPushout
    (sq : IsPullback p g f (specBaseChange (R := R) (D := D)))
    {U : X.Opens} (hU : IsAffineOpen U) :
    IsPushout ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top)
      (CommRingCat.ofHom (algebraMap R D)) (p.appLE U (p ⁻¹ᵁ U) le_rfl)
      ((Scheme.ΓSpecIso (.of D)).inv ≫ g.appLE ⊤ (p ⁻¹ᵁ U) le_top) := by
  haveI : IsAffineHom p :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
  haveI : IsAffine (U : Scheme.{u}) := hU
  haveI : IsAffine ((p ⁻¹ᵁ U : Y.Opens) : Scheme.{u}) := hU.preimage p
  have restricted : IsPullback (p ∣_ U) ((p ⁻¹ᵁ U).ι ≫ g) (U.ι ≫ f)
      (specBaseChange (R := R) (D := D)) :=
    (isPullback_morphismRestrict p U).paste_vert sq
  refine (isPushout_appTop_of_isPullback restricted).of_iso (Scheme.ΓSpecIso (.of R)) U.topIso
    (Scheme.ΓSpecIso (.of D)) (p ⁻¹ᵁ U).topIso ?_ ?_ ?_ ?_
  · rw [Iso.hom_inv_id_assoc]
    exact Scheme.Opens.ι_comp_appTop_topIso_hom f U
  · exact Scheme.ΓSpecIso_naturality _
  · exact morphismRestrict_appTop_comp_topIso_hom p U
  · rw [Iso.hom_inv_id_assoc]
    exact Scheme.Opens.ι_comp_appTop_topIso_hom g _

private noncomputable def affineSectionTensorEquiv
    (sq : IsPullback p g f (specBaseChange (R := R) (D := D)))
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
    { e : D ⊗[R] Γ(X, U) ≃+ Γ(Y, p ⁻¹ᵁ U) // ∀ d s,
      e (d ⊗ₜ[R] s) =
        ((Scheme.ΓSpecIso (.of D)).inv ≫ g.appLE ⊤ (p ⁻¹ᵁ U) le_top).hom d *
          (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom s } := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom g (p ⁻¹ᵁ U)
  letI := (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  letI : Algebra R Γ(Y, p ⁻¹ᵁ U) := Algebra.compHom _ (algebraMap R D)
  letI : IsScalarTower R D Γ(Y, p ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq' rfl
  have chartPushout := affineSectionPushout sq hU
  letI : IsScalarTower R Γ(X, U) Γ(Y, p ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom chartPushout.w.symm)
  letI : Algebra.IsPushout R D Γ(X, U) Γ(Y, p ⁻¹ᵁ U) :=
    CommRingCat.isPushout_iff_isPushout.mp chartPushout.flip
  refine ⟨(Algebra.IsPushout.equiv R D Γ(X, U) Γ(Y, p ⁻¹ᵁ U)).toAddEquiv, fun d s => ?_⟩
  exact Algebra.IsPushout.equiv_tmul R D Γ(X, U) Γ(Y, p ⁻¹ᵁ U) d s

private theorem appLE_congr {X Y : Scheme.{u}} {a b : X ⟶ Y} (hab : a = b)
    {U : Y.Opens} {V : X.Opens} (ha : V ≤ a ⁻¹ᵁ U) (hb : V ≤ b ⁻¹ᵁ U) :
    a.appLE U V ha = b.appLE U V hb := by
  subst b
  rfl

private theorem appLESquare {X₀ X₁ Y₀ Y₁ : Scheme.{u}}
    (p₀ : Y₀ ⟶ X₀) (p₁ : Y₁ ⟶ X₁) (w : X₁ ⟶ X₀) (v : Y₁ ⟶ Y₀)
    (hw : p₁ ≫ w = v ≫ p₀) {U : X₀.Opens} {V : X₁.Opens} (h : V ≤ w ⁻¹ᵁ U)
    (hv : p₁ ⁻¹ᵁ V ≤ v ⁻¹ᵁ (p₀ ⁻¹ᵁ U)) :
    w.appLE U V h ≫ p₁.appLE V (p₁ ⁻¹ᵁ V) le_rfl =
      p₀.appLE U (p₀ ⁻¹ᵁ U) le_rfl ≫ v.appLE (p₀ ⁻¹ᵁ U) (p₁ ⁻¹ᵁ V) hv := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr hw _ _

private theorem appLE_top_comp {X₀ X₁ T : Scheme.{u}}
    {f₀ : X₀ ⟶ T} {f₁ : X₁ ⟶ T} (w : X₁ ⟶ X₀)
    (hw : w ≫ f₀ = f₁) {U : X₀.Opens} {V : X₁.Opens} (h : V ≤ w ⁻¹ᵁ U) :
    f₀.appLE ⊤ U le_top ≫ w.appLE U V h = f₁.appLE ⊤ V le_top :=
  (Scheme.Hom.appLE_comp_appLE w f₀ ⊤ U V le_top h).trans (appLE_congr hw _ _)

private noncomputable def chartMap {X₀ X₁ : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (.of R)} {f₁ : X₁ ⟶ Spec (.of R)} (w : X₁ ⟶ X₀)
    (hw : w ≫ f₀ = f₁) {U : X₀.Opens} {V : X₁.Opens} (h : V ≤ w ⁻¹ᵁ U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f₀ U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f₁ V
    Γ(X₀, U) →ₐ[R] Γ(X₁, V) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f₀ U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f₁ V
  refine { toRingHom := (w.appLE U V h).hom, commutes' := fun r => ?_ }
  exact congrArg (fun k : Γ(Spec (.of R), ⊤) ⟶ Γ(X₁, V) =>
    ((Scheme.ΓSpecIso (.of R)).inv ≫ k).hom r) (appLE_top_comp w hw h)

private theorem affineSectionTensorEquiv_naturality {X₀ X₁ Y₀ Y₁ : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (.of R)} {f₁ : X₁ ⟶ Spec (.of R)}
    {g₀ : Y₀ ⟶ Spec (.of D)} {g₁ : Y₁ ⟶ Spec (.of D)}
    {p₀ : Y₀ ⟶ X₀} {p₁ : Y₁ ⟶ X₁}
    (sq₀ : IsPullback p₀ g₀ f₀ (specBaseChange (R := R) (D := D)))
    (sq₁ : IsPullback p₁ g₁ f₁ (specBaseChange (R := R) (D := D)))
    (w : X₁ ⟶ X₀) (v : Y₁ ⟶ Y₀)
    (hw : w ≫ f₀ = f₁) (hv : v ≫ g₀ = g₁) (hsq : p₁ ≫ w = v ≫ p₀)
    {U : X₀.Opens} {V : X₁.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ w ⁻¹ᵁ U) (h' : p₁ ⁻¹ᵁ V ≤ v ⁻¹ᵁ (p₀ ⁻¹ᵁ U)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f₀ U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f₁ V
    ∀ z : D ⊗[R] Γ(X₀, U),
      (affineSectionTensorEquiv sq₁ hV).1 ((chartMap w hw h).toLinearMap.lTensor D z) =
        (v.appLE _ _ h').hom ((affineSectionTensorEquiv sq₀ hU).1 z) := by
  intro z
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f₀ U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f₁ V
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul d a =>
    rw [LinearMap.lTensor_tmul, (affineSectionTensorEquiv sq₁ hV).2,
      (affineSectionTensorEquiv sq₀ hU).2, map_mul]
    have hd := congrArg (fun k : Γ(Spec (.of D), ⊤) ⟶ Γ(Y₁, p₁ ⁻¹ᵁ V) =>
      ((Scheme.ΓSpecIso (.of D)).inv ≫ k).hom d) (appLE_top_comp v hv h')
    have ha := congrArg (fun k : Γ(X₀, U) ⟶ Γ(Y₁, p₁ ⁻¹ᵁ V) => k.hom a)
      (appLESquare p₀ p₁ w v hsq h h')
    exact congrArg₂ (· * ·) hd.symm ha
  | add z z' hz hz' => simp only [map_add, hz, hz']

private theorem affineSectionTensorEquiv_restrict
    (sq : IsPullback p g f (specBaseChange (R := R) (D := D)))
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (h' : p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f V
    ∀ z : D ⊗[R] Γ(X, U),
      (affineSectionTensorEquiv sq hV).1
          ((Scheme.TwoAffineOpenCover.restrictAlgHom f h).toLinearMap.lTensor D z) =
        (Y.presheaf.map (homOfLE h').op).hom ((affineSectionTensorEquiv sq hU).1 z) := by
  intro z
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f V
  have hmap : (chartMap (𝟙 X) (Category.id_comp f) h).toLinearMap =
      (Scheme.TwoAffineOpenCover.restrictAlgHom f h).toLinearMap := by
    refine LinearMap.ext fun a => ?_
    change (Scheme.Hom.appLE (𝟙 X) U V h).hom a = (X.presheaf.map (homOfLE h).op).hom a
    exact congrArg (fun k : Γ(X, U) ⟶ Γ(X, V) => k.hom a) (Category.id_comp _)
  have hsq : p ≫ 𝟙 X = 𝟙 Y ≫ p := (Category.comp_id p).trans (Category.id_comp p).symm
  calc
    _ = (Scheme.Hom.appLE (𝟙 Y) (p ⁻¹ᵁ U) (p ⁻¹ᵁ V) h').hom
        ((affineSectionTensorEquiv sq hU).1 z) := by
      simpa only [hmap] using
        affineSectionTensorEquiv_naturality sq sq (𝟙 X) (𝟙 Y) (Category.id_comp f)
          (Category.id_comp g) hsq hU hV h h' z
    _ = _ :=
      congrArg (fun k : Γ(Y, p ⁻¹ᵁ U) ⟶ Γ(Y, p ⁻¹ᵁ V) =>
        k.hom ((affineSectionTensorEquiv sq hU).1 z)) (Category.id_comp _)

end AffineBaseChange

section SquareZero

variable {R N A : Type u} [CommRing R] [AddCommGroup N] [Module R N]
variable [AddCommGroup A] [Module R A]

/-- The square-zero summand of sections after tensoring over the base ring. -/
private def squareZeroCoefficient (A : Type u) [AddCommGroup A] [Module R A] :
    TrivSqZeroExt R N ⊗[R] A →ₗ[R] A ⊗[R] N :=
  (TensorProduct.comm R N A).toLinearMap.comp ((TrivSqZeroExt.sndHom R N).rTensor A)

/-- Insert coefficient sections into the square-zero part of the base change. -/
private def squareZeroInsert (A : Type u) [AddCommGroup A] [Module R A] :
    A ⊗[R] N →ₗ[R] TrivSqZeroExt R N ⊗[R] A :=
  ((TrivSqZeroExt.inrHom R N).rTensor A).comp (TensorProduct.comm R A N).toLinearMap

private theorem squareZeroCoefficient_insert (z : A ⊗[R] N) :
    squareZeroCoefficient A (squareZeroInsert A z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a n => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem squareZeroCoefficient_naturality
    {B : Type u} [AddCommGroup B] [Module R B] (i : A →ₗ[R] B)
    (z : TrivSqZeroExt R N ⊗[R] A) :
    squareZeroCoefficient B (i.lTensor (TrivSqZeroExt R N) z) =
      i.rTensor N (squareZeroCoefficient A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul d a => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem squareZeroInsert_naturality
    {B : Type u} [AddCommGroup B] [Module R B] (i : A →ₗ[R] B)
    (z : A ⊗[R] N) :
    squareZeroInsert B (i.rTensor N z) = i.lTensor (TrivSqZeroExt R N) (squareZeroInsert A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a n => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem squareZeroSplit_naturality
    {B A' B' : Type u} [AddCommGroup B] [Module R B] [AddCommGroup A'] [AddCommGroup B']
    (eA : TrivSqZeroExt R N ⊗[R] A ≃+ A') (eB : TrivSqZeroExt R N ⊗[R] B ≃+ B')
    (i : A →ₗ[R] B) (j : A' →+ B')
    (h : ∀ z, eB (i.lTensor (TrivSqZeroExt R N) z) = j (eA z)) :
    (∀ z, squareZeroCoefficient B (eB.symm (j z)) =
        i.rTensor N (squareZeroCoefficient A (eA.symm z))) ∧
      (∀ z, eB (squareZeroInsert B (i.rTensor N z)) = j (eA (squareZeroInsert A z))) := by
  constructor
  · intro z
    have hs : eB.symm (j z) = i.lTensor (TrivSqZeroExt R N) (eA.symm z) :=
      eB.injective (by rw [eB.apply_symm_apply, h, eA.apply_symm_apply])
    rw [hs]
    exact squareZeroCoefficient_naturality i (eA.symm z)
  · intro z
    rw [squareZeroInsert_naturality, h]

end SquareZero

section CechBaseChange

open WeilModuliSmallLiftAxisH1
open WeilModuliSmallLiftRosatiRigid (OneCochain restrictSection)

variable {S X X' : Scheme.{u}} [IsAffine S]
variable {N : Type u} [AddCommGroup N] [Module Γ(S, ⊤) N]

private def coefficientOppositeModule : Module (Γ(S, ⊤))ᵐᵒᵖ N :=
  Module.compHom N
    { toFun := MulOpposite.unop
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun a b => mul_comm (MulOpposite.unop b) (MulOpposite.unop a) }

attribute [local instance] coefficientOppositeModule

private theorem coefficientCentralScalar : IsCentralScalar Γ(S, ⊤) N :=
  ⟨fun _ _ => rfl⟩

attribute [local instance] coefficientCentralScalar

variable {f : X ⟶ S} {i : X' ⟶ X}

private noncomputable def baseChangeCover (i : X' ⟶ X) [IsAffineHom i]
    (K : X.OrderedAffineCover) : X'.OrderedAffineCover where
  ι := K.ι
  instFintype := K.instFintype
  instLinearOrder := K.instLinearOrder
  U a := i ⁻¹ᵁ K.U a
  isAffineOpen a := (K.isAffineOpen a).preimage i
  iSup_eq_top := i.iSup_preimage_eq_top K.iSup_eq_top

private abbrev IsSquareZeroBaseChange (f : X ⟶ S) (i : X' ⟶ X)
    (g : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))) : Prop :=
  IsPullback i g (f ≫ S.isoSpec.hom)
    (specBaseChange (R := Γ(S, ⊤)) (D := TrivSqZeroExt Γ(S, ⊤) N))

private noncomputable abbrev squareZeroBaseMap :
    Spec (.of (TrivSqZeroExt Γ(S, ⊤) N)) ⟶ Spec (.of Γ(S, ⊤)) :=
  specBaseChange

private noncomputable abbrev squareZeroBaseChange (f : X ⟶ S) :=
  pullback (f ≫ S.isoSpec.hom) (squareZeroBaseMap (S := S) (N := N))

private theorem squareZeroBaseChange_isPullback (f : X ⟶ S) :
    IsSquareZeroBaseChange (N := N) f
      (pullback.fst (f ≫ S.isoSpec.hom) (squareZeroBaseMap (S := S) (N := N)))
      (pullback.snd (f ≫ S.isoSpec.hom) (squareZeroBaseMap (S := S) (N := N))) :=
  IsPullback.of_hasPullback _ _

private noncomputable def squareZeroBaseChangeMap {Y : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S} (w : X ⟶ Y) (hw : w ≫ g = f) :
    squareZeroBaseChange (N := N) f ⟶ squareZeroBaseChange (N := N) g :=
  (squareZeroBaseChange_isPullback (N := N) g).lift
    (pullback.fst _ _ ≫ w) (pullback.snd _ _) (by
      rw [Category.assoc, ← Category.assoc w, hw]
      exact (squareZeroBaseChange_isPullback (N := N) f).w)

private theorem squareZeroBaseChangeMap_fst {Y : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S} (w : X ⟶ Y) (hw : w ≫ g = f) :
    squareZeroBaseChangeMap (N := N) w hw ≫ pullback.fst _ _ = pullback.fst _ _ ≫ w :=
  (squareZeroBaseChange_isPullback (N := N) g).lift_fst _ _ _

private theorem squareZeroBaseChangeMap_snd {Y : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S} (w : X ⟶ Y) (hw : w ≫ g = f) :
    squareZeroBaseChangeMap (N := N) w hw ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (squareZeroBaseChange_isPullback (N := N) g).lift_snd _ _ _

private theorem squareZeroBaseChangeMap_comp {Y Z : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S} {d : Z ⟶ S} (a : X ⟶ Y) (b : Y ⟶ Z)
    (ha : a ≫ g = f) (hb : b ≫ d = g) :
    squareZeroBaseChangeMap (N := N) (a ≫ b) (by rw [Category.assoc, hb, ha]) =
      squareZeroBaseChangeMap (N := N) a ha ≫ squareZeroBaseChangeMap (N := N) b hb := by
  let B := squareZeroBaseMap (S := S) (N := N)
  let i := pullback.fst (f ≫ S.isoSpec.hom) B
  let j := pullback.fst (g ≫ S.isoSpec.hom) B
  let k := pullback.fst (d ≫ S.isoSpec.hom) B
  let π := pullback.snd (f ≫ S.isoSpec.hom) B
  let ρ := pullback.snd (g ≫ S.isoSpec.hom) B
  let τ := pullback.snd (d ≫ S.isoSpec.hom) B
  have hab : (a ≫ b) ≫ d = f := by rw [Category.assoc, hb, ha]
  let a' := squareZeroBaseChangeMap (N := N) a ha
  let b' := squareZeroBaseChangeMap (N := N) b hb
  let ab' := squareZeroBaseChangeMap (N := N) (a ≫ b) hab
  have haF : a' ≫ j = i ≫ a := squareZeroBaseChangeMap_fst (N := N) a ha
  have hbF : b' ≫ k = j ≫ b := squareZeroBaseChangeMap_fst (N := N) b hb
  have habF : ab' ≫ k = i ≫ (a ≫ b) := squareZeroBaseChangeMap_fst (N := N) (a ≫ b) hab
  have haS : a' ≫ ρ = π := squareZeroBaseChangeMap_snd (N := N) a ha
  have hbS : b' ≫ τ = ρ := squareZeroBaseChangeMap_snd (N := N) b hb
  have habS : ab' ≫ τ = π := squareZeroBaseChangeMap_snd (N := N) (a ≫ b) hab
  apply (squareZeroBaseChange_isPullback (N := N) d).hom_ext
  · change ab' ≫ k = (a' ≫ b') ≫ k
    rw [habF, Category.assoc a', hbF, ← Category.assoc a', haF, Category.assoc]
  · change ab' ≫ τ = (a' ≫ b') ≫ τ
    rw [habS, Category.assoc a', hbS, haS]

private theorem squareZeroBaseChange_product {Y P : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q f g) :
    IsPullback (squareZeroBaseChangeMap (N := N) (g := f) p rfl)
      (squareZeroBaseChangeMap (N := N) q sq.w.symm) (pullback.snd _ _) (pullback.snd _ _) := by
  let b := squareZeroBaseMap (S := S) (N := N)
  let k := pullback.fst ((p ≫ f) ≫ S.isoSpec.hom) b
  let j := pullback.fst (g ≫ S.isoSpec.hom) b
  let ρ := pullback.snd (g ≫ S.isoSpec.hom) b
  let q' := squareZeroBaseChangeMap (N := N) q sq.w.symm
  have hs : IsPullback p q (f ≫ S.isoSpec.hom) (g ≫ S.isoSpec.hom) :=
    sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) S.isoSpec
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.id_comp])
  have houter : IsPullback k (q' ≫ ρ) (q ≫ g ≫ S.isoSpec.hom) b := by
    rw [show q' ≫ ρ = pullback.snd ((p ≫ f) ≫ S.isoSpec.hom) b from
      squareZeroBaseChangeMap_snd (N := N) q sq.w.symm, ← Category.assoc, ← sq.w]
    exact squareZeroBaseChange_isPullback (N := N) (p ≫ f)
  have hface : IsPullback k q' q j :=
    IsPullback.of_bot houter (squareZeroBaseChangeMap_fst (N := N) q sq.w.symm).symm
      (squareZeroBaseChange_isPullback (N := N) g)
  exact hs.paste_twist_right (squareZeroBaseChange_isPullback (N := N) f) j ρ
    (squareZeroBaseChange_isPullback (N := N) g).w k q' hface
    (squareZeroBaseChangeMap_fst (N := N) (g := f) p rfl)
    ((squareZeroBaseChangeMap_snd (N := N) (g := f) p rfl).trans
      (squareZeroBaseChangeMap_snd (N := N) q sq.w.symm).symm)

private theorem universalAppTop_baseChange {Y T : Scheme.{u}}
    {f : X ⟶ S} {b : T ⟶ S} {i : Y ⟶ X} {π : Y ⟶ T} (sq : IsPullback i π f b)
    (h : ∀ {W : Scheme.{u}} (t : W ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    {W : Scheme.{u}} (t : W ⟶ T) : Function.Bijective (pullback.snd π t).appTop := by
  have pasted := (IsPullback.of_hasPullback π t).paste_horiz sq
  rw [← pasted.isoPullback_hom_snd, Scheme.Hom.comp_appTop]
  haveI : IsIso pasted.isoPullback.hom.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map pasted.isoPullback.hom.op))
  exact (ConcreteCategory.bijective_of_isIso pasted.isoPullback.hom.appTop).comp (h (t ≫ b))

private theorem universalAppTop_comp {Y : Scheme.{u}}
    (f : X ⟶ S) (p : Y ⟶ X)
    (hf : ∀ {W : Scheme.{u}} (t : W ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    (hp : ∀ {W : Scheme.{u}} (t : W ⟶ X), Function.Bijective (pullback.snd p t).appTop)
    {W : Scheme.{u}} (t : W ⟶ S) : Function.Bijective (pullback.snd (p ≫ f) t).appTop := by
  let r := pullback.fst f t
  have sq := ((IsPullback.of_hasPullback p r).flip.paste_horiz
    (IsPullback.of_hasPullback f t).flip).flip
  haveI : IsIso sq.isoPullback.inv.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map sq.isoPullback.inv.op))
  rw [← sq.isoPullback_inv_snd, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  exact (ConcreteCategory.bijective_of_isIso sq.isoPullback.inv.appTop).comp
    ((hp r).comp (hf t))

private theorem squareZeroBaseChange_toBase_isPullback (f : X ⟶ S) :
    let b := squareZeroBaseMap (S := S) (N := N)
    IsPullback (pullback.fst (f ≫ S.isoSpec.hom) b) (pullback.snd (f ≫ S.isoSpec.hom) b)
      f (b ≫ S.isoSpec.inv) := by
  dsimp only
  refine (squareZeroBaseChange_isPullback (N := N) f).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) S.isoSpec.symm ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp]

private theorem squareZeroBaseChange_universalAppTop (f : X ⟶ S)
    (h : ∀ {W : Scheme.{u}} (t : W ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    {W : Scheme.{u}} (t : W ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))) :
    Function.Bijective (pullback.snd
      (pullback.snd (f ≫ S.isoSpec.hom) (squareZeroBaseMap (S := S) (N := N))) t).appTop :=
  universalAppTop_baseChange (squareZeroBaseChange_toBase_isPullback (N := N) f) h t

private noncomputable def squareZeroChartEquiv
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    {U : X.Opens} (hU : IsAffineOpen U) :
    TrivSqZeroExt Γ(S, ⊤) N ⊗[Γ(S, ⊤)] RelativeSections f U ≃+ Γ(X', i ⁻¹ᵁ U) :=
  (affineSectionTensorEquiv (R := Γ(S, ⊤)) (D := TrivSqZeroExt Γ(S, ⊤) N) sq hU).1

private noncomputable def projectChart
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    {U : X.Opens} (hU : IsAffineOpen U) :
    Γ(X', i ⁻¹ᵁ U) →+ CoefficientSections N f U :=
  (squareZeroCoefficient (RelativeSections f U)).toAddMonoidHom.comp
    (squareZeroChartEquiv (f := f) (N := N) sq hU).symm.toAddMonoidHom

private noncomputable def insertChart
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    {U : X.Opens} (hU : IsAffineOpen U) :
    CoefficientSections N f U →+ Γ(X', i ⁻¹ᵁ U) :=
  (squareZeroChartEquiv (f := f) (N := N) sq hU).toAddMonoidHom.comp
    (squareZeroInsert (RelativeSections f U)).toAddMonoidHom

private theorem projectChart_insertChart
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    {U : X.Opens} (hU : IsAffineOpen U)
    (z : CoefficientSections N f U) :
    projectChart (f := f) (N := N) sq hU (insertChart (f := f) (N := N) sq hU z) = z := by
  change squareZeroCoefficient (RelativeSections f U)
    ((squareZeroChartEquiv (f := f) (N := N) sq hU).symm
      ((squareZeroChartEquiv (f := f) (N := N) sq hU) (squareZeroInsert (RelativeSections f U) z))) = z
  rw [AddEquiv.symm_apply_apply]
  exact squareZeroCoefficient_insert z

private theorem chartSplit_restrict
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) (h' : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U) :
    (∀ z, projectChart (f := f) (N := N) sq hV (restrictSection h' z) =
        restrictCoefficient N f h (projectChart (f := f) (N := N) sq hU z)) ∧
      (∀ z, insertChart (f := f) (N := N) sq hV (restrictCoefficient N f h z) =
        restrictSection h' (insertChart (f := f) (N := N) sq hU z)) := by
  let F := f ≫ S.isoSpec.hom
  letI := Scheme.TwoAffineOpenCover.algebraOfHom F U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom F V
  exact squareZeroSplit_naturality
    (squareZeroChartEquiv (f := f) (N := N) sq hU) (squareZeroChartEquiv (f := f) (N := N) sq hV)
    (Scheme.TwoAffineOpenCover.restrictAlgHom F h).toLinearMap
    (restrictSection h').toAddMonoidHom (affineSectionTensorEquiv_restrict sq hU hV h h')

private theorem chartSplit_pullback {Y Y' : Scheme.{u}} {g : Y ⟶ S} {j : Y' ⟶ Y}
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    {ρ : Y' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq₀ : IsSquareZeroBaseChange (N := N) f i π)
    (sq₁ : IsSquareZeroBaseChange (N := N) g j ρ)
    (w : Y ⟶ X) (v : Y' ⟶ X') (hw : w ≫ f = g) (hv : v ≫ π = ρ)
    (hsq : j ≫ w = v ≫ i)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ w ⁻¹ᵁ U) (h' : j ⁻¹ᵁ V ≤ v ⁻¹ᵁ (i ⁻¹ᵁ U)) :
    (∀ z, projectChart (f := g) (N := N) sq₁ hV ((v.appLE _ _ h').hom z) =
        pullbackCoefficient N f g w hw h (projectChart (f := f) (N := N) sq₀ hU z)) ∧
      (∀ z, insertChart (f := g) (N := N) sq₁ hV (pullbackCoefficient N f g w hw h z) =
        (v.appLE _ _ h').hom (insertChart (f := f) (N := N) sq₀ hU z)) := by
  let F := f ≫ S.isoSpec.hom
  let G := g ≫ S.isoSpec.hom
  letI := Scheme.TwoAffineOpenCover.algebraOfHom F U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom G V
  have hcomp : w ≫ F = G :=
    (Category.assoc w f S.isoSpec.hom).symm.trans (congrArg (· ≫ S.isoSpec.hom) hw)
  exact squareZeroSplit_naturality
    (squareZeroChartEquiv (f := f) (N := N) sq₀ hU)
    (squareZeroChartEquiv (f := g) (N := N) sq₁ hV)
    (chartMap w hcomp h).toLinearMap (v.appLE _ _ h').hom.toAddMonoidHom
    (affineSectionTensorEquiv_naturality sq₀ sq₁ w v hcomp hv hsq hU hV h h')

private theorem baseChangeRefinement {Y Y' : Scheme.{u}} {j : Y' ⟶ Y}
    [IsAffineHom i] [IsAffineHom j] {w : Y ⟶ X} {v : Y' ⟶ X'}
    (hsq : j ≫ w = v ≫ i) {K : X.OrderedAffineCover} {L : Y.OrderedAffineCover}
    {index : L.ι → K.ι} (h : ∀ a, L.U a ≤ w ⁻¹ᵁ K.U (index a))
    (a : (baseChangeCover j L).ι) :
    (baseChangeCover j L).U a ≤ v ⁻¹ᵁ (baseChangeCover i K).U (index a) := by
  change j ⁻¹ᵁ L.U a ≤ (v ≫ i) ⁻¹ᵁ K.U (index a)
  rw [← hsq]
  exact j.preimage_mono (h a)

variable {I : Type u} {U : I → X.Opens}

private noncomputable def projectCochain
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    (h₂ : ∀ a b, IsAffineOpen (U a ⊓ U b)) :
    OneCochain (fun a => i ⁻¹ᵁ U a) →+ CoefficientOneCochain N f U where
  toFun z a b := projectChart (f := f) (N := N) sq (h₂ a b) (z a b)
  map_zero' := by
    funext a b
    exact (projectChart (f := f) (N := N) sq (h₂ a b)).map_zero'
  map_add' z w := by
    funext a b
    exact (projectChart (f := f) (N := N) sq (h₂ a b)).map_add' (z a b) (w a b)

private noncomputable def insertCochain
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    (h₂ : ∀ a b, IsAffineOpen (U a ⊓ U b))
    (z : CoefficientOneCochain N f U) :
    OneCochain (fun a => i ⁻¹ᵁ U a) :=
  fun a b => insertChart (f := f) (N := N) sq (h₂ a b) (z a b)

private theorem projectCochain_insertCochain
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    (h₂ : ∀ a b, IsAffineOpen (U a ⊓ U b))
    (z : CoefficientOneCochain N f U) :
    projectCochain (f := f) (N := N) (sq := sq) (h₂ := h₂)
      (insertCochain (f := f) (N := N) (sq := sq) (h₂ := h₂) z) = z :=
  funext fun a => funext fun b => projectChart_insertChart (f := f) (N := N) sq (h₂ a b) (z a b)

private theorem projectCochain_refinedPullback {Y Y' : Scheme.{u}}
    {g : Y ⟶ S} {j : Y' ⟶ Y} [IsAffineHom i] [IsAffineHom j]
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    {ρ : Y' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq₀ : IsSquareZeroBaseChange (N := N) f i π)
    (sq₁ : IsSquareZeroBaseChange (N := N) g j ρ)
    (w : Y ⟶ X) (v : Y' ⟶ X') (hw : w ≫ f = g) (hv : v ≫ π = ρ)
    (hsq : j ≫ w = v ≫ i) (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover)
    (index : L.ι → K.ι) (h : ∀ a, L.U a ≤ w ⁻¹ᵁ K.U (index a))
    (hK : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (hL : ∀ a b, IsAffineOpen (L.U a ⊓ L.U b))
    (z : OneCochain (baseChangeCover i K).U) (a b : L.ι) :
    projectCochain (f := g) (N := N) sq₁ hL
        (refinedPullbackOneCochain v (baseChangeCover i K) (baseChangeCover j L)
          index (baseChangeRefinement hsq h) z) a b =
      pullbackCoefficient N f g w hw (inf_le_inf (h a) (h b))
        (projectCochain (f := f) (N := N) sq₀ hK z (index a) (index b)) :=
  (chartSplit_pullback sq₀ sq₁ w v hw hv hsq (hK (index a) (index b)) (hL a b)
    (inf_le_inf (h a) (h b))
    (inf_le_inf (baseChangeRefinement hsq h a) (baseChangeRefinement hsq h b))).1
    (z (index a) (index b))

private theorem insertCochain_refinedPullback {Y Y' : Scheme.{u}}
    {g : Y ⟶ S} {j : Y' ⟶ Y} [IsAffineHom i] [IsAffineHom j]
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    {ρ : Y' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq₀ : IsSquareZeroBaseChange (N := N) f i π)
    (sq₁ : IsSquareZeroBaseChange (N := N) g j ρ)
    (w : Y ⟶ X) (v : Y' ⟶ X') (hw : w ≫ f = g) (hv : v ≫ π = ρ)
    (hsq : j ≫ w = v ≫ i) (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover)
    (index : L.ι → K.ι) (h : ∀ a, L.U a ≤ w ⁻¹ᵁ K.U (index a))
    (hK : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (hL : ∀ a b, IsAffineOpen (L.U a ⊓ L.U b))
    (z : CoefficientOneCochain N f K.U) :
    insertCochain sq₁ hL (fun a b => pullbackCoefficient N f g w hw
      (inf_le_inf (h a) (h b)) (z (index a) (index b))) =
      refinedPullbackOneCochain v (baseChangeCover i K) (baseChangeCover j L)
        index (baseChangeRefinement hsq h) (insertCochain sq₀ hK z) := by
  funext a b
  exact (chartSplit_pullback sq₀ sq₁ w v hw hv hsq (hK (index a) (index b)) (hL a b)
    (inf_le_inf (h a) (h b))
    (inf_le_inf (baseChangeRefinement hsq h a) (baseChangeRefinement hsq h b))).2
    (z (index a) (index b))

private theorem projectCochain_cocycle
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    (h₂ : ∀ a b, IsAffineOpen (U a ⊓ U b))
    (h₃ : ∀ a b c, IsAffineOpen (U a ⊓ U b ⊓ U c))
    {z : OneCochain (fun a => i ⁻¹ᵁ U a)}
    (hz : IsStructureCechCocycle (fun a => i ⁻¹ᵁ U a) z) :
    IsCoefficientCocycle N f U (projectCochain (f := f) (N := N) (sq := sq) (h₂ := h₂) z) := by
  intro a b c
  let h₁₂ : U a ⊓ U b ⊓ U c ≤ U a ⊓ U b := inf_le_left
  let h₂₃ : U a ⊓ U b ⊓ U c ≤ U b ⊓ U c :=
    le_inf (inf_le_left.trans inf_le_right) inf_le_right
  let h₁₃ : U a ⊓ U b ⊓ U c ≤ U a ⊓ U c :=
    le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hab := (chartSplit_restrict (f := f) (N := N)
    sq (h₂ a b) (h₃ a b c) h₁₂ (i.preimage_mono h₁₂)).1 (z a b)
  have hbc := (chartSplit_restrict (f := f) (N := N)
    sq (h₂ b c) (h₃ a b c) h₂₃ (i.preimage_mono h₂₃)).1 (z b c)
  have hac := (chartSplit_restrict (f := f) (N := N)
    sq (h₂ a c) (h₃ a b c) h₁₃ (i.preimage_mono h₁₃)).1 (z a c)
  let project := projectChart (f := f) (N := N) sq (h₃ a b c)
  have hc := congrArg project (hz a b c)
  have hadd := project.map_add' (restrictSection (i.preimage_mono h₁₂) (z a b))
    (restrictSection (i.preimage_mono h₂₃) (z b c))
  exact (congrArg₂ (· + ·) hab.symm hbc.symm).trans (hadd.symm.trans (hc.trans hac))

private theorem insertCochain_cocycle
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    (h₂ : ∀ a b, IsAffineOpen (U a ⊓ U b))
    (h₃ : ∀ a b c, IsAffineOpen (U a ⊓ U b ⊓ U c))
    {z : CoefficientOneCochain N f U}
    (hz : IsCoefficientCocycle N f U z) :
    IsStructureCechCocycle (fun a => i ⁻¹ᵁ U a) (insertCochain (f := f) (N := N) (sq := sq) (h₂ := h₂) z) := by
  intro a b c
  let h₁₂ : U a ⊓ U b ⊓ U c ≤ U a ⊓ U b := inf_le_left
  let h₂₃ : U a ⊓ U b ⊓ U c ≤ U b ⊓ U c :=
    le_inf (inf_le_left.trans inf_le_right) inf_le_right
  let h₁₃ : U a ⊓ U b ⊓ U c ≤ U a ⊓ U c :=
    le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hab := (chartSplit_restrict (f := f) (N := N)
    sq (h₂ a b) (h₃ a b c) h₁₂ (i.preimage_mono h₁₂)).2 (z a b)
  have hbc := (chartSplit_restrict (f := f) (N := N)
    sq (h₂ b c) (h₃ a b c) h₂₃ (i.preimage_mono h₂₃)).2 (z b c)
  have hac := (chartSplit_restrict (f := f) (N := N)
    sq (h₂ a c) (h₃ a b c) h₁₃ (i.preimage_mono h₁₃)).2 (z a c)
  have hc := congrArg (insertChart (f := f) (N := N) sq (h₃ a b c)) (hz a b c)
  rw [map_add, hab, hbc, hac] at hc
  exact hc

private theorem projectCochain_coboundary
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    (h₂ : ∀ a b, IsAffineOpen (U a ⊓ U b))
    (h₁ : ∀ a, IsAffineOpen (U a))
    {z : OneCochain (fun a => i ⁻¹ᵁ U a)}
    (hz : IsStructureCechCoboundary (fun a => i ⁻¹ᵁ U a) z) :
    IsCoefficientCoboundary N f U (projectCochain (f := f) (N := N) (sq := sq) (h₂ := h₂) z) := by
  obtain ⟨s, hs⟩ := hz
  refine ⟨fun a => projectChart (f := f) (N := N) sq (h₁ a) (s a), fun a b => ?_⟩
  let hleft : U a ⊓ U b ≤ U a := inf_le_left
  let hright : U a ⊓ U b ≤ U b := inf_le_right
  have ha := (chartSplit_restrict (f := f) (N := N)
    sq (h₁ a) (h₂ a b) hleft (i.preimage_mono hleft)).1 (s a)
  have hb := (chartSplit_restrict (f := f) (N := N)
    sq (h₁ b) (h₂ a b) hright (i.preimage_mono hright)).1 (s b)
  let project := projectChart (f := f) (N := N) sq (h₂ a b)
  have hc := congrArg project (hs a b)
  have hsub := map_sub project (restrictSection (i.preimage_mono hright) (s b))
    (restrictSection (i.preimage_mono hleft) (s a))
  exact hc.trans (hsub.trans (congrArg₂ (· - ·) hb ha))

private theorem insertCochain_coboundary
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (sq : IsSquareZeroBaseChange (N := N) f i π)
    (h₂ : ∀ a b, IsAffineOpen (U a ⊓ U b))
    (h₁ : ∀ a, IsAffineOpen (U a))
    {z : CoefficientOneCochain N f U}
    (hz : IsCoefficientCoboundary N f U z) :
    IsStructureCechCoboundary (fun a => i ⁻¹ᵁ U a) (insertCochain sq h₂ z) := by
  obtain ⟨s, hs⟩ := hz
  refine ⟨fun a => insertChart (f := f) (N := N) sq (h₁ a) (s a), fun a b => ?_⟩
  let hleft : U a ⊓ U b ≤ U a := inf_le_left
  let hright : U a ⊓ U b ≤ U b := inf_le_right
  have ha := (chartSplit_restrict (f := f) (N := N)
    sq (h₁ a) (h₂ a b) hleft (i.preimage_mono hleft)).2 (s a)
  have hb := (chartSplit_restrict (f := f) (N := N)
    sq (h₁ b) (h₂ a b) hright (i.preimage_mono hright)).2 (s b)
  have hc := congrArg (insertChart (f := f) (N := N) sq (h₂ a b)) (hs a b)
  rw [map_sub, hb, ha] at hc
  exact hc

private theorem projectProductDecomposition {Y P Y' P' : Scheme.{u}}
    {g : Y ⟶ S} {j : Y' ⟶ Y} {k : P' ⟶ P}
    [IsAffineHom i] [IsAffineHom j] [IsAffineHom k]
    {π : X' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    {ρ : Y' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    {τ : P' ⟶ Spec (.of (TrivSqZeroExt Γ(S, ⊤) N))}
    (p : P ⟶ X) (q : P ⟶ Y) (comm : p ≫ f = q ≫ g)
    (p' : P' ⟶ X') (q' : P' ⟶ Y')
    (sqX : IsSquareZeroBaseChange (N := N) f i π)
    (sqY : IsSquareZeroBaseChange (N := N) g j ρ)
    (sqP : IsSquareZeroBaseChange (N := N) (p ≫ f) k τ)
    (hp' : p' ≫ π = τ) (hq' : q' ≫ ρ = τ)
    (hp : k ≫ p = p' ≫ i) (hq : k ≫ q = q' ≫ j)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a))
    (hK : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (hL : ∀ a b, IsAffineOpen (L.U a ⊓ L.U b))
    (hM : ∀ a b, IsAffineOpen (M.U a ⊓ M.U b))
    (x : OneCochain (baseChangeCover i K).U)
    (y : OneCochain (baseChangeCover j L).U)
    (z : OneCochain (baseChangeCover k M).U)
    (hz : IsStructureCechCoboundary (baseChangeCover k M).U
      (z - (refinedPullbackOneCochain p' (baseChangeCover i K) (baseChangeCover k M)
          left (baseChangeRefinement hp hleft) x +
        refinedPullbackOneCochain q' (baseChangeCover j L) (baseChangeCover k M)
          right (baseChangeRefinement hq hright) y))) :
    let xp : CoefficientOneCochain N (p ≫ f) M.U := fun a b =>
      pullbackCoefficient N f (p ≫ f) p rfl (inf_le_inf (hleft a) (hleft b))
        (projectCochain (f := f) (N := N) sqX hK x (left a) (left b))
    let yq : CoefficientOneCochain N (p ≫ f) M.U := fun a b =>
      pullbackCoefficient N g (p ≫ f) q comm.symm (inf_le_inf (hright a) (hright b))
        (projectCochain (f := g) (N := N) sqY hL y (right a) (right b))
    IsCoefficientCoboundary N (p ≫ f) M.U
      (projectCochain (f := p ≫ f) (N := N) sqP hM z - (xp + yq)) := by
  let xp := refinedPullbackOneCochain p' (baseChangeCover i K) (baseChangeCover k M)
    left (baseChangeRefinement hp hleft) x
  let yq := refinedPullbackOneCochain q' (baseChangeCover j L) (baseChangeCover k M)
    right (baseChangeRefinement hq hright) y
  let project := projectCochain (f := p ≫ f) (N := N) sqP hM
  have hx := funext fun a => funext fun b =>
    projectCochain_refinedPullback sqX sqP p p' rfl hp' hp K M left hleft hK hM x a b
  have hy := funext fun a => funext fun b =>
    projectCochain_refinedPullback sqY sqP q q' comm.symm hq' hq L M right hright hL hM y a b
  have hboundary := projectCochain_coboundary (f := p ≫ f) (N := N)
    sqP hM M.isAffineOpen (z := z - (xp + yq)) hz
  change project xp = _ at hx
  change project yq = _ at hy
  have hsum := (project.map_add xp yq).trans (congrArg₂ (· + ·) hx hy)
  have heq := (map_sub project z (xp + yq)).trans (congrArg (project z - ·) hsum)
  exact (congrArg (IsCoefficientCoboundary N (p ≫ f) M.U) heq).mp hboundary

private theorem structureUnitDecomposition {T Y P : Scheme.{u}} [IsAffine T]
    {f : X ⟶ T} {g : Y ⟶ T} {p : P ⟶ X} {q : P ⟶ Y}
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a))
    (comparison : StructureCechProductDegreeOne f g p q K L M left right hleft hright)
    (hf : ∀ {W : Scheme.{u}} (t : W ⟶ T), Function.Bijective (pullback.snd f t).appTop)
    (hg : ∀ {W : Scheme.{u}} (t : W ⟶ T), Function.Bijective (pullback.snd g t).appTop)
    (z : structureCechCocycles M.U) :
    ∃ (x : structureCechCocycles K.U) (y : structureCechCocycles L.U),
      IsStructureCechCoboundary M.U
        (z.1 - (refinedPullbackOneCochain p K M left hleft x.1 +
          refinedPullbackOneCochain q L M right hright y.1)) := by
  exact comparison.2 hf hg z

private theorem coefficientUnitDecomposition {Y P : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g]
    [QuasiCompact f] [QuasiCompact g] [IsSeparated f] [IsSeparated g]
    (p : P ⟶ X) (q : P ⟶ Y) (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a))
    (hf : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    (hg : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd g t).appTop)
    (z : CoefficientOneCochain N (p ≫ f) M.U) (hz : IsCoefficientCocycle N (p ≫ f) M.U z) :
    ∃ (x : CoefficientOneCochain N f K.U) (y : CoefficientOneCochain N g L.U),
      IsCoefficientCocycle N f K.U x ∧ IsCoefficientCocycle N g L.U y ∧
        IsCoefficientCoboundary N (p ≫ f) M.U
          (z - ((fun a b => pullbackCoefficient N f (p ≫ f) p rfl
                (inf_le_inf (hleft a) (hleft b)) (x (left a) (left b))) +
            (fun a b => pullbackCoefficient N g (p ≫ f) q sq.w.symm
                (inf_le_inf (hright a) (hright b)) (y (right a) (right b))))) := by
  let b := squareZeroBaseMap (S := S) (N := N)
  let i := pullback.fst (f ≫ S.isoSpec.hom) b
  let j := pullback.fst (g ≫ S.isoSpec.hom) b
  let k := pullback.fst ((p ≫ f) ≫ S.isoSpec.hom) b
  let π := pullback.snd (f ≫ S.isoSpec.hom) b
  let ρ := pullback.snd (g ≫ S.isoSpec.hom) b
  let τ := pullback.snd ((p ≫ f) ≫ S.isoSpec.hom) b
  let p' := squareZeroBaseChangeMap (N := N) (g := f) p rfl
  let q' := squareZeroBaseChangeMap (N := N) q sq.w.symm
  have sqX : IsSquareZeroBaseChange (N := N) f i π := squareZeroBaseChange_isPullback f
  have sqY : IsSquareZeroBaseChange (N := N) g j ρ := squareZeroBaseChange_isPullback g
  have sqP : IsSquareZeroBaseChange (N := N) (p ≫ f) k τ :=
    squareZeroBaseChange_isPullback (p ≫ f)
  have sq' : IsPullback p' q' π ρ := squareZeroBaseChange_product (N := N) sq
  have hp' : p' ≫ π = τ := squareZeroBaseChangeMap_snd (N := N) (g := f) p rfl
  have hq' : q' ≫ ρ = τ := squareZeroBaseChangeMap_snd (N := N) q sq.w.symm
  have hp : k ≫ p = p' ≫ i := (squareZeroBaseChangeMap_fst (N := N) (g := f) p rfl).symm
  have hq : k ≫ q = q' ≫ j := (squareZeroBaseChangeMap_fst (N := N) q sq.w.symm).symm
  haveI : IsAffineHom i := MorphismProperty.of_isPullback (P := @IsAffineHom) sqX.flip inferInstance
  haveI : IsAffineHom j := MorphismProperty.of_isPullback (P := @IsAffineHom) sqY.flip inferInstance
  haveI : IsAffineHom k := MorphismProperty.of_isPullback (P := @IsAffineHom) sqP.flip inferInstance
  have fBase := squareZeroBaseChange_toBase_isPullback (N := N) f
  have gBase := squareZeroBaseChange_toBase_isPullback (N := N) g
  haveI : Flat π := MorphismProperty.of_isPullback (P := @Flat) fBase inferInstance
  haveI : Flat ρ := MorphismProperty.of_isPullback (P := @Flat) gBase inferInstance
  haveI : QuasiCompact π := MorphismProperty.of_isPullback (P := @QuasiCompact) fBase inferInstance
  haveI : QuasiCompact ρ := MorphismProperty.of_isPullback (P := @QuasiCompact) gBase inferInstance
  haveI : IsSeparated π := MorphismProperty.of_isPullback (P := @IsSeparated) fBase inferInstance
  haveI : IsSeparated ρ := MorphismProperty.of_isPullback (P := @IsSeparated) gBase inferInstance
  haveI : IsSeparated p := MorphismProperty.of_isPullback (P := @IsSeparated) sq.flip inferInstance
  have hK a b := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated (f ≫ S.isoSpec.hom)
    (K.isAffineOpen a) (K.isAffineOpen b)
  have hL a b := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated (g ≫ S.isoSpec.hom)
    (L.isAffineOpen a) (L.isAffineOpen b)
  have hM a b := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated ((p ≫ f) ≫ S.isoSpec.hom)
    (M.isAffineOpen a) (M.isAffineOpen b)
  have hK₃ a b c := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated (f ≫ S.isoSpec.hom)
    (hK a b) (K.isAffineOpen c)
  have hL₃ a b c := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated (g ≫ S.isoSpec.hom)
    (hL a b) (L.isAffineOpen c)
  have hM₃ a b c := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated ((p ≫ f) ≫ S.isoSpec.hom)
    (hM a b) (M.isAffineOpen c)
  let z' : structureCechCocycles (baseChangeCover k M).U :=
    ⟨insertCochain sqP hM z, insertCochain_cocycle sqP hM hM₃ hz⟩
  let K' := baseChangeCover i K
  let L' := baseChangeCover j L
  let M' := baseChangeCover k M
  have hleft' := baseChangeRefinement hp hleft
  have hright' := baseChangeRefinement hq hright
  have cmp := structureCechProduct_degreeOne π ρ p' q' sq' K' L' M' left right hleft' hright'
  obtain ⟨x, y, h⟩ := structureUnitDecomposition K' L' M' left right hleft' hright' cmp
    (squareZeroBaseChange_universalAppTop (N := N) f hf)
    (squareZeroBaseChange_universalAppTop (N := N) g hg) z'
  have hboundary := projectProductDecomposition p q sq.w p' q' sqX sqY sqP hp' hq' hp hq
    K L M left right hleft hright hK hL hM x.1 y.1 (insertCochain sqP hM z) h
  let x₀ := projectCochain sqX hK x.1
  let y₀ := projectCochain sqY hL y.1
  let xp : CoefficientOneCochain N (p ≫ f) M.U := fun a b =>
    pullbackCoefficient N f (p ≫ f) p rfl (inf_le_inf (hleft a) (hleft b)) (x₀ (left a) (left b))
  let yq : CoefficientOneCochain N (p ≫ f) M.U := fun a b =>
    pullbackCoefficient N g (p ≫ f) q sq.w.symm (inf_le_inf (hright a) (hright b))
      (y₀ (right a) (right b))
  let boundary (w : CoefficientOneCochain N (p ≫ f) M.U) :=
    IsCoefficientCoboundary N (p ≫ f) M.U (w - (xp + yq))
  have hproject := projectCochain_insertCochain (f := p ≫ f) (N := N) (U := M.U) sqP hM z
  exact ⟨x₀, y₀, projectCochain_cocycle sqX hK hK₃ x.2, projectCochain_cocycle sqY hL hL₃ y.2,
    (congrArg boundary hproject).mp hboundary⟩

private theorem squareZeroBaseChange_axisRestrictions_injective {Y P : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g]
    [QuasiCompact f] [QuasiCompact g] [IsSeparated f] [IsSeparated g]
    (p : P ⟶ X) (q : P ⟶ Y) (sq : IsPullback p q f g)
    (a : X ⟶ P) (b : Y ⟶ P) (ha : a ≫ p = 𝟙 X) (hb : b ≫ q = 𝟙 Y)
    (hcross : p ≫ a ≫ q = q ≫ (b ≫ p) ≫ a ≫ q)
    (hf : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    (hg : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd g t).appTop) :
    let haS : a ≫ (p ≫ f) = f := by rw [← Category.assoc, ha, Category.id_comp]
    let hbS : b ≫ (p ≫ f) = g := by rw [sq.w, ← Category.assoc, hb, Category.id_comp]
    Function.Injective ((structureH1Pullback (squareZeroBaseChangeMap (N := N) a haS)).prod
      (structureH1Pullback (squareZeroBaseChangeMap (N := N) b hbS))) := by
  let B := squareZeroBaseMap (S := S) (N := N)
  let i := pullback.fst (f ≫ S.isoSpec.hom) B
  let j := pullback.fst (g ≫ S.isoSpec.hom) B
  let k := pullback.fst ((p ≫ f) ≫ S.isoSpec.hom) B
  let π := pullback.snd (f ≫ S.isoSpec.hom) B
  let ρ := pullback.snd (g ≫ S.isoSpec.hom) B
  let τ := pullback.snd ((p ≫ f) ≫ S.isoSpec.hom) B
  have haS : a ≫ (p ≫ f) = f := by rw [← Category.assoc, ha, Category.id_comp]
  have hbS : b ≫ (p ≫ f) = g := by rw [sq.w, ← Category.assoc, hb, Category.id_comp]
  let p' := squareZeroBaseChangeMap (N := N) (g := f) p rfl
  let q' := squareZeroBaseChangeMap (N := N) q sq.w.symm
  let a' := squareZeroBaseChangeMap (N := N) a haS
  let b' := squareZeroBaseChangeMap (N := N) b hbS
  have sqX : IsSquareZeroBaseChange (N := N) f i π := squareZeroBaseChange_isPullback f
  have sqY : IsSquareZeroBaseChange (N := N) g j ρ := squareZeroBaseChange_isPullback g
  have hpF : p' ≫ i = k ≫ p := squareZeroBaseChangeMap_fst (N := N) (g := f) p rfl
  have hqF : q' ≫ j = k ≫ q := squareZeroBaseChangeMap_fst (N := N) q sq.w.symm
  have haF : a' ≫ k = i ≫ a := squareZeroBaseChangeMap_fst (N := N) a haS
  have hbF : b' ≫ k = j ≫ b := squareZeroBaseChangeMap_fst (N := N) b hbS
  have hpS : p' ≫ π = τ := squareZeroBaseChangeMap_snd (N := N) (g := f) p rfl
  have hqS : q' ≫ ρ = τ := squareZeroBaseChangeMap_snd (N := N) q sq.w.symm
  have haS' : a' ≫ τ = π := squareZeroBaseChangeMap_snd (N := N) a haS
  have hbS' : b' ≫ τ = ρ := squareZeroBaseChangeMap_snd (N := N) b hbS
  have ha' : a' ≫ p' = 𝟙 _ := by
    apply sqX.hom_ext
    · change (a' ≫ p') ≫ i = (𝟙 _) ≫ i
      rw [Category.assoc, hpF, reassoc_of% haF, ha, Category.comp_id, Category.id_comp]
    · change (a' ≫ p') ≫ π = (𝟙 _) ≫ π
      rw [Category.assoc, hpS, haS', Category.id_comp]
  have hb' : b' ≫ q' = 𝟙 _ := by
    apply sqY.hom_ext
    · change (b' ≫ q') ≫ j = (𝟙 _) ≫ j
      rw [Category.assoc, hqF, reassoc_of% hbF, hb, Category.comp_id, Category.id_comp]
    · change (b' ≫ q') ≫ ρ = (𝟙 _) ≫ ρ
      rw [Category.assoc, hqS, hbS', Category.id_comp]
  have hcross' : p' ≫ a' ≫ q' = q' ≫ (b' ≫ p') ≫ a' ≫ q' := by
    apply sqY.hom_ext
    · change (p' ≫ a' ≫ q') ≫ j = (q' ≫ (b' ≫ p') ≫ a' ≫ q') ≫ j
      simp only [Category.assoc, hqF, reassoc_of% haF, reassoc_of% hpF, reassoc_of% hbF,
        reassoc_of% hqF]
      exact congrArg (k ≫ ·) (by simpa only [Category.assoc] using hcross)
    · change (p' ≫ a' ≫ q') ≫ ρ = (q' ≫ (b' ≫ p') ≫ a' ≫ q') ≫ ρ
      simp only [Category.assoc, hqS, haS', hpS, hbS']
  have fBase := squareZeroBaseChange_toBase_isPullback (N := N) f
  have gBase := squareZeroBaseChange_toBase_isPullback (N := N) g
  haveI : Flat π := MorphismProperty.of_isPullback (P := @Flat) fBase inferInstance
  haveI : Flat ρ := MorphismProperty.of_isPullback (P := @Flat) gBase inferInstance
  haveI : QuasiCompact π := MorphismProperty.of_isPullback (P := @QuasiCompact) fBase inferInstance
  haveI : QuasiCompact ρ := MorphismProperty.of_isPullback (P := @QuasiCompact) gBase inferInstance
  haveI : IsSeparated π := MorphismProperty.of_isPullback (P := @IsSeparated) fBase inferInstance
  haveI : IsSeparated ρ := MorphismProperty.of_isPullback (P := @IsSeparated) gBase inferInstance
  have hsurj := StructureH1Kunneth.structureH1_projection_sum_surjective π ρ p' q'
    (squareZeroBaseChange_product (N := N) sq)
    (squareZeroBaseChange_universalAppTop (N := N) f hf)
    (squareZeroBaseChange_universalAppTop (N := N) g hg)
  exact StructureH1Kunneth.axisRestrictions_injective_of_projection_sum p' q' a' b'
    ha' hb' hcross' hsurj

private theorem coefficientCechClass {P : Scheme.{u}}
    (d : P ⟶ S) [IsSeparated d] (M : P.OrderedAffineCover)
    {z : CoefficientOneCochain N d M.U} (hz : IsCoefficientCocycle N d M.U z) :
    ∃ x : StructureH1 (pullback (d ≫ S.isoSpec.hom) (squareZeroBaseMap (S := S) (N := N))),
      (x = 0 → IsCoefficientCoboundary N d M.U z) ∧
      ∀ {W : Scheme.{u}} (g : W ⟶ S) [IsSeparated g] (w : W ⟶ P) (hw : w ≫ d = g)
        (C : W.OrderedAffineCover) (index : C.ι → M.ι)
        (h : ∀ i, C.U i ≤ w ⁻¹ᵁ M.U (index i)),
        IsCoefficientCoboundary N g C.U (fun i j =>
          pullbackCoefficient N d g w hw (inf_le_inf (h i) (h j)) (z (index i) (index j))) →
        structureH1Pullback (squareZeroBaseChangeMap (N := N) w hw) x = 0 := by
  let B := squareZeroBaseMap (S := S) (N := N)
  let k := pullback.fst (d ≫ S.isoSpec.hom) B
  let τ := pullback.snd (d ≫ S.isoSpec.hom) B
  have sqP : IsSquareZeroBaseChange (N := N) d k τ := squareZeroBaseChange_isPullback d
  haveI : IsAffineHom k := MorphismProperty.of_isPullback (P := @IsAffineHom) sqP.flip inferInstance
  have hM u v := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated (d ≫ S.isoSpec.hom)
    (M.isAffineOpen u) (M.isAffineOpen v)
  have hM₃ u v w := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated
    (d ≫ S.isoSpec.hom) (hM u v) (M.isAffineOpen w)
  let M' := baseChangeCover k M
  let z' : structureCechCocycles M'.U :=
    ⟨insertCochain sqP hM z, insertCochain_cocycle sqP hM hM₃ hz⟩
  obtain ⟨compare, _, hker, hnat⟩ := structureCechH1_affineCover_surjective.{u}
  have axis_zero {W : Scheme.{u}} (g : W ⟶ S) (w : W ⟶ P) (hw : w ≫ d = g)
      (C : W.OrderedAffineCover) (index : C.ι → M.ι)
      (h : ∀ u, C.U u ≤ w ⁻¹ᵁ M.U (index u)) (hC : ∀ u v, IsAffineOpen (C.U u ⊓ C.U v))
      (hwz : IsCoefficientCoboundary N g C.U (fun u v =>
        pullbackCoefficient N d g w hw (inf_le_inf (h u) (h v)) (z (index u) (index v)))) :
      structureH1Pullback (squareZeroBaseChangeMap (N := N) w hw) (compare _ M' z') = 0 := by
    let v := squareZeroBaseChangeMap (N := N) w hw
    let l := pullback.fst (g ≫ S.isoSpec.hom) B
    let σ := pullback.snd (g ≫ S.isoSpec.hom) B
    have sqW : IsSquareZeroBaseChange (N := N) g l σ := squareZeroBaseChange_isPullback g
    haveI : IsAffineHom l := MorphismProperty.of_isPullback (P := @IsAffineHom) sqW.flip inferInstance
    let C' := baseChangeCover l C
    have hfst : l ≫ w = v ≫ k := (squareZeroBaseChangeMap_fst (N := N) w hw).symm
    have hsnd : v ≫ τ = σ := squareZeroBaseChangeMap_snd (N := N) w hw
    have hvz : IsStructureCechCoboundary C'.U
        (refinedPullbackOneCochain v M' C' index (baseChangeRefinement hfst h) z'.1) :=
      (insertCochain_refinedPullback sqP sqW w v hw hsnd hfst M C index h hM hC z) ▸
        insertCochain_coboundary sqW hC C.isAffineOpen hwz
    have hc := isStructureCechCocycle_of_coboundary hvz
    exact (hnat v M' C' index (baseChangeRefinement hfst h) z' hc).symm.trans ((hker _ C' _).2 hvz)
  refine ⟨compare _ M' z', ?_, ?_⟩
  · intro hzero
    have hc := projectCochain_coboundary sqP hM M.isAffineOpen ((hker _ M' z').1 hzero)
    rw [show z'.1 = insertCochain sqP hM z from rfl, projectCochain_insertCochain] at hc
    exact hc
  · intro W g inst w hw C index h hwz
    have hC u v := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated (g ≫ S.isoSpec.hom)
      (C.isAffineOpen u) (C.isAffineOpen v)
    exact axis_zero g w hw C index h hC hwz

private theorem coefficientCechCoboundary_of_two_axes {Y P : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g]
    [QuasiCompact f] [QuasiCompact g] [IsSeparated f] [IsSeparated g]
    (p : P ⟶ X) (q : P ⟶ Y) (sq : IsPullback p q f g)
    (a : X ⟶ P) (b : Y ⟶ P) (ha : a ≫ p = 𝟙 X) (hb : b ≫ q = 𝟙 Y)
    (hcross : p ≫ a ≫ q = q ≫ (b ≫ p) ≫ a ≫ q)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : K.ι → M.ι) (right : L.ι → M.ι)
    (hleft : ∀ i, K.U i ≤ a ⁻¹ᵁ M.U (left i))
    (hright : ∀ j, L.U j ≤ b ⁻¹ᵁ M.U (right j))
    (hf : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    (hg : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd g t).appTop)
    {z : CoefficientOneCochain N (p ≫ f) M.U}
    (hz : IsCoefficientCocycle N (p ≫ f) M.U z)
    (hza : IsCoefficientCoboundary N f K.U (fun i j =>
      pullbackCoefficient N (p ≫ f) f a (by rw [← Category.assoc, ha, Category.id_comp])
        (inf_le_inf (hleft i) (hleft j)) (z (left i) (left j))))
    (hzb : IsCoefficientCoboundary N g L.U (fun i j =>
      pullbackCoefficient N (p ≫ f) g b (by rw [sq.w, ← Category.assoc, hb, Category.id_comp])
        (inf_le_inf (hright i) (hright j)) (z (right i) (right j)))) :
    IsCoefficientCoboundary N (p ≫ f) M.U z := by
  haveI : IsSeparated p := MorphismProperty.of_isPullback (P := @IsSeparated) sq.flip inferInstance
  have haS : a ≫ (p ≫ f) = f := by rw [← Category.assoc, ha, Category.id_comp]
  have hbS : b ≫ (p ≫ f) = g := by rw [sq.w, ← Category.assoc, hb, Category.id_comp]
  obtain ⟨x, hzero, haxis⟩ := coefficientCechClass (p ≫ f) M hz
  apply hzero
  apply squareZeroBaseChange_axisRestrictions_injective (N := N) f g p q sq a b ha hb hcross hf hg
  change (structureH1Pullback (squareZeroBaseChangeMap (N := N) a haS) x,
      structureH1Pullback (squareZeroBaseChangeMap (N := N) b hbS) x) =
    (structureH1Pullback (squareZeroBaseChangeMap (N := N) a haS) 0,
      structureH1Pullback (squareZeroBaseChangeMap (N := N) b hbS) 0)
  rw [haxis f a haS K left hleft hza, haxis g b hbS L right hright hzb, map_zero, map_zero]

private theorem coefficientCechCoboundary_of_three_axes {P Q : Scheme.{u}}
    (f : X ⟶ S) [Flat f] [QuasiCompact f] [IsSeparated f]
    (p : P ⟶ X) (q : P ⟶ X) (sq : IsPullback p q f f)
    (r : Q ⟶ P) (s : Q ⟶ X) (sq₃ : IsPullback r s (p ≫ f) f)
    (a b : X ⟶ P) (c : P ⟶ Q) (e : X ⟶ Q)
    (ha : a ≫ p = 𝟙 X) (hb : b ≫ q = 𝟙 X)
    (hc : c ≫ r = 𝟙 P) (he : e ≫ s = 𝟙 X)
    (hcross : p ≫ a ≫ q = q ≫ (b ≫ p) ≫ a ≫ q)
    (hcross₃ : r ≫ c ≫ s = s ≫ (e ≫ r) ≫ c ≫ s)
    (hf : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    (M : Q.OrderedAffineCover) {z : CoefficientOneCochain N (r ≫ p ≫ f) M.U}
    (hz : IsCoefficientCocycle N (r ≫ p ≫ f) M.U z) :
    let F := r ≫ p ≫ f
    let VanishesAlong (w : X ⟶ Q) (hw : w ≫ F = f) :=
      ∃ (K : X.OrderedAffineCover) (index : K.ι → M.ι)
        (h : ∀ i, K.U i ≤ w ⁻¹ᵁ M.U (index i)),
        IsCoefficientCoboundary N f K.U (fun i j =>
          pullbackCoefficient N F f w hw (inf_le_inf (h i) (h j)) (z (index i) (index j)))
    VanishesAlong (a ≫ c) (by rw [Category.assoc, ← Category.assoc c, hc, Category.id_comp,
      ← Category.assoc, ha, Category.id_comp]) →
    VanishesAlong (b ≫ c) (by rw [Category.assoc, ← Category.assoc c, hc, Category.id_comp,
      sq.w, ← Category.assoc, hb, Category.id_comp]) →
    VanishesAlong e (by
      change e ≫ (r ≫ (p ≫ f)) = f
      rw [sq₃.w, ← Category.assoc, he, Category.id_comp]) →
    IsCoefficientCoboundary N F M.U z := by
  intro F VanishesAlong h₁ h₂ h₃
  haveI : Flat p := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  haveI : QuasiCompact p := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  haveI : IsSeparated p := MorphismProperty.of_isPullback (P := @IsSeparated) sq.flip inferInstance
  haveI : IsSeparated r := MorphismProperty.of_isPullback (P := @IsSeparated) sq₃.flip inferInstance
  haveI : IsSeparated F := inferInstanceAs (IsSeparated (r ≫ p ≫ f))
  have hpair {T : Scheme.{u}} (t : T ⟶ S) : Function.Bijective (pullback.snd (p ≫ f) t).appTop :=
    universalAppTop_comp f p hf (universalAppTop_baseChange sq.flip hf) t
  have haS : a ≫ (p ≫ f) = f := by rw [← Category.assoc, ha, Category.id_comp]
  have hbS : b ≫ (p ≫ f) = f := by rw [sq.w, ← Category.assoc, hb, Category.id_comp]
  have hcS : c ≫ F = p ≫ f := by
    change c ≫ (r ≫ (p ≫ f)) = p ≫ f
    rw [← Category.assoc, hc, Category.id_comp]
  have heS : e ≫ F = f := by
    change e ≫ (r ≫ (p ≫ f)) = f
    rw [sq₃.w, ← Category.assoc, he, Category.id_comp]
  have hacS : (a ≫ c) ≫ F = f := by rw [Category.assoc, hcS, haS]
  have hbcS : (b ≫ c) ≫ F = f := by rw [Category.assoc, hcS, hbS]
  obtain ⟨x, hzero, haxis⟩ := coefficientCechClass F M hz
  obtain ⟨K₁, i₁, hK₁, hz₁⟩ := h₁
  obtain ⟨K₂, i₂, hK₂, hz₂⟩ := h₂
  obtain ⟨K₃, i₃, hK₃, hz₃⟩ := h₃
  have hz₁' := haxis f (a ≫ c) hacS K₁ i₁ hK₁ hz₁
  have hz₂' := haxis f (b ≫ c) hbcS K₂ i₂ hK₂ hz₂
  have hz₃' := haxis f e heS K₃ i₃ hK₃ hz₃
  rw [squareZeroBaseChangeMap_comp a c haS hcS, StructureH1Kunneth.pullback_comp] at hz₁'
  rw [squareZeroBaseChangeMap_comp b c hbS hcS, StructureH1Kunneth.pullback_comp] at hz₂'
  let c' := squareZeroBaseChangeMap (N := N) c hcS
  let e' := squareZeroBaseChangeMap (N := N) e heS
  have hleft : structureH1Pullback c' x = 0 := by
    apply squareZeroBaseChange_axisRestrictions_injective (N := N) f f p q sq a b ha hb hcross hf hf
    change (structureH1Pullback (squareZeroBaseChangeMap (N := N) a haS) (structureH1Pullback c' x),
        structureH1Pullback (squareZeroBaseChangeMap (N := N) b hbS) (structureH1Pullback c' x)) =
      (structureH1Pullback (squareZeroBaseChangeMap (N := N) a haS) 0,
        structureH1Pullback (squareZeroBaseChangeMap (N := N) b hbS) 0)
    rw [hz₁', hz₂', map_zero, map_zero]
  apply hzero
  apply squareZeroBaseChange_axisRestrictions_injective (N := N) (p ≫ f) f r s sq₃ c e hc he
    hcross₃ hpair hf
  change (structureH1Pullback c' x, structureH1Pullback e' x) =
    (structureH1Pullback c' 0, structureH1Pullback e' 0)
  rw [hleft, hz₃', map_zero, map_zero]

#print axioms squareZeroBaseChangeMap_comp
#print axioms universalAppTop_comp
#print axioms insertCochain_refinedPullback
#print axioms insertCochain_coboundary
#print axioms squareZeroBaseChange_axisRestrictions_injective
#print axioms coefficientCechClass
#print axioms coefficientCechCoboundary_of_two_axes
#print axioms coefficientCechCoboundary_of_three_axes

end CechBaseChange

section CoefficientCup

variable {S X Y Z : Scheme.{u}} [IsAffine S]
variable {N : Type u} [AddCommGroup N] [Module Γ(S, ⊤) N]
variable {f : X ⟶ S} {g : Y ⟶ S} {d : Z ⟶ S}

private theorem restrictCoefficient_tmul {U V : X.Opens} (h : V ≤ U)
    (a : RelativeSections f U) (n : N) :
    restrictCoefficient N f h (a ⊗ₜ n) =
      (show RelativeSections f V from (X.presheaf.map (homOfLE h).op).hom a) ⊗ₜ n := by
  rw [restrictCoefficient, LinearMap.rTensor_tmul]
  rfl

private theorem pullbackCoefficient_tmul (w : Y ⟶ X) (hw : w ≫ f = g)
    {U : X.Opens} {V : Y.Opens} (h : V ≤ w ⁻¹ᵁ U) (a : RelativeSections f U) (n : N) :
    pullbackCoefficient N f g w hw h (a ⊗ₜ n) =
      (show RelativeSections g V from (w.appLE U V h).hom a) ⊗ₜ n := by
  let F := f ≫ S.isoSpec.hom
  let G := g ≫ S.isoSpec.hom
  letI := Scheme.TwoAffineOpenCover.algebraOfHom F U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom G V
  have hcomp : w ≫ F = G :=
    (Category.assoc w f S.isoSpec.hom).symm.trans (congrArg (· ≫ S.isoSpec.hom) hw)
  exact LinearMap.rTensor_tmul N (chartMap w hcomp h).toLinearMap n a

private theorem multiplyCoefficient_tmul {U : X.Opens} (s : Γ(X, U))
    (a : RelativeSections f U) (n : N) :
    multiplyCoefficient N f s (a ⊗ₜ n) =
      (show RelativeSections f U from s * (show Γ(X, U) from a)) ⊗ₜ n := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ S.isoSpec.hom) U
  exact LinearMap.rTensor_tmul N (LinearMap.mulLeft Γ(S, ⊤) s) n a

private theorem multiplyCoefficient_one {U : X.Opens} (z : CoefficientSections N f U) :
    multiplyCoefficient N f (1 : Γ(X, U)) z = z := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ S.isoSpec.hom) U
  change (LinearMap.mulLeft Γ(S, ⊤) (1 : Γ(X, U))).rTensor N z = z
  simp only [LinearMap.mulLeft_one, LinearMap.rTensor_id]
  rfl

private noncomputable def weightedCoefficient (w : Y ⟶ X) (hw : w ≫ f = g)
    (v : Y ⟶ Z) (hv : v ≫ d = g) {U : X.Opens} {V : Y.Opens} (h : V ≤ w ⁻¹ᵁ U) :
    RelativeSections d ⊤ →ₗ[Γ(S, ⊤)]
      CoefficientSections N f U →ₗ[Γ(S, ⊤)] CoefficientSections N g V := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (d ≫ S.isoSpec.hom) ⊤
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (g ≫ S.isoSpec.hom) V
  let pull := pullbackCoefficient N f g w hw h
  let onScalars := (chartMap (R := Γ(S, ⊤)) (f₀ := d ≫ S.isoSpec.hom)
    (f₁ := g ≫ S.isoSpec.hom) v
    ((Category.assoc v d S.isoSpec.hom).symm.trans (congrArg (· ≫ S.isoSpec.hom) hv))
    (U := ⊤) (V := V) le_top).toLinearMap
  let mul := ((LinearMap.rTensorHom N).comp (LinearMap.mul Γ(S, ⊤) Γ(Y, V))).comp onScalars
  exact
    { toFun := fun s => (mul s).comp pull
      map_add' := fun s t => LinearMap.ext fun z => congrArg (fun l => l (pull z)) (map_add mul s t)
      map_smul' := fun r s => LinearMap.ext fun z => congrArg (fun l => l (pull z)) (map_smul mul r s) }

private theorem weightedCoefficient_apply (w : Y ⟶ X) (hw : w ≫ f = g)
    (v : Y ⟶ Z) (hv : v ≫ d = g) {U : X.Opens} {V : Y.Opens} (h : V ≤ w ⁻¹ᵁ U)
    (s : RelativeSections d ⊤) (z : CoefficientSections N f U) :
    weightedCoefficient w hw v hv h s z =
      multiplyCoefficient N g ((v.appLE ⊤ V le_top).hom s)
        (pullbackCoefficient N f g w hw h z) := by
  rfl

private theorem weightedCoefficient_restrict (w : Y ⟶ X) (hw : w ≫ f = g)
    (v : Y ⟶ Z) (hv : v ≫ d = g) (s : RelativeSections d ⊤)
    {U U' : X.Opens} {V V' : Y.Opens} (hU : U' ≤ U) (hV : V' ≤ V)
    (h : V ≤ w ⁻¹ᵁ U) (h' : V' ≤ w ⁻¹ᵁ U') (z : CoefficientSections N f U) :
    restrictCoefficient N g hV (weightedCoefficient w hw v hv h s z) =
      weightedCoefficient w hw v hv h' s (restrictCoefficient N f hU z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a n =>
    have hweight : v.appLE ⊤ V le_top ≫ Y.presheaf.map (homOfLE hV).op =
        v.appLE ⊤ V' le_top := v.appLE_map le_top (homOfLE hV).op
    have hpull : w.appLE U V h ≫ Y.presheaf.map (homOfLE hV).op =
        X.presheaf.map (homOfLE hU).op ≫ w.appLE U' V' h' :=
      (w.appLE_map h (homOfLE hV).op).trans (w.map_appLE h' (homOfLE hU).op).symm
    have hweight' : (Y.presheaf.map (homOfLE hV).op).hom ((v.appLE ⊤ V le_top).hom s) =
        (v.appLE ⊤ V' le_top).hom s :=
      congrArg (fun (φ : Γ(Z, ⊤) ⟶ Γ(Y, V')) => φ.hom s) hweight
    have hpull' : (Y.presheaf.map (homOfLE hV).op).hom ((w.appLE U V h).hom a) =
        (w.appLE U' V' h').hom ((X.presheaf.map (homOfLE hU).op).hom a) :=
      congrArg (fun (φ : Γ(X, U) ⟶ Γ(Y, V')) => φ.hom a) hpull
    have hmul := (map_mul (Y.presheaf.map (homOfLE hV).op).hom
      ((v.appLE ⊤ V le_top).hom s) ((w.appLE U V h).hom a)).trans
        (congrArg₂ (fun x y : Γ(Y, V') => x * y) hweight' hpull')
    simp only [weightedCoefficient_apply, restrictCoefficient_tmul, pullbackCoefficient_tmul,
      multiplyCoefficient_tmul]
    exact congrArg (fun b : RelativeSections g V' => b ⊗ₜ[Γ(S, ⊤)] n) hmul
  | add a b ha hb => simp only [map_add, ha, hb]

variable {I J : Type u} {U : I → X.Opens} {V : J → Y.Opens}

private noncomputable def coefficientCup (w : Y ⟶ X) (hw : w ≫ f = g)
    (v : Y ⟶ Z) (hv : v ≫ d = g) (index : J → I)
    (h : ∀ a, V a ≤ w ⁻¹ᵁ U (index a)) :
    RelativeSections d ⊤ ⊗[Γ(S, ⊤)] CoefficientOneCochain N f U →ₗ[Γ(S, ⊤)]
      CoefficientOneCochain N g V := by
  let weight a b := weightedCoefficient (N := N) w hw v hv
    (U := U (index a) ⊓ U (index b)) (V := V a ⊓ V b) (inf_le_inf (h a) (h b))
  let eval a b : CoefficientOneCochain N f U →ₗ[Γ(S, ⊤)]
      CoefficientSections N f (U (index a) ⊓ U (index b)) :=
    (LinearMap.proj (R := Γ(S, ⊤))
      (φ := fun j => CoefficientSections N f (U (index a) ⊓ U j)) (index b)).comp
        (LinearMap.proj (R := Γ(S, ⊤))
          (φ := fun i => ∀ j, CoefficientSections N f (U i ⊓ U j)) (index a))
  refine TensorProduct.lift
    { toFun := fun s => LinearMap.pi fun a => LinearMap.pi fun b =>
        (weight a b s).comp (eval a b)
      map_add' := fun s t => LinearMap.ext fun z => funext fun a => funext fun b => ?_
      map_smul' := fun r s => LinearMap.ext fun z => funext fun a => funext fun b => ?_ }
  · exact congrArg (fun l => l (z (index a) (index b))) (map_add (weight a b) s t)
  · exact congrArg (fun l => l (z (index a) (index b))) (map_smul (weight a b) r s)

private theorem coefficientCup_tmul (w : Y ⟶ X) (hw : w ≫ f = g)
    (v : Y ⟶ Z) (hv : v ≫ d = g) (index : J → I)
    (h : ∀ a, V a ≤ w ⁻¹ᵁ U (index a))
    (s : RelativeSections d ⊤) (x : CoefficientOneCochain N f U) (a b : J) :
    coefficientCup w hw v hv index h (s ⊗ₜ x) a b =
      weightedCoefficient w hw v hv (inf_le_inf (h a) (h b)) s (x (index a) (index b)) := by
  rw [coefficientCup, TensorProduct.lift.tmul]
  rfl

private theorem coefficientCup_cocycle (w : Y ⟶ X) (hw : w ≫ f = g)
    (v : Y ⟶ Z) (hv : v ≫ d = g) (index : J → I)
    (h : ∀ a, V a ≤ w ⁻¹ᵁ U (index a)) (s : RelativeSections d ⊤)
    {x : CoefficientOneCochain N f U} (hx : IsCoefficientCocycle N f U x) :
    IsCoefficientCocycle N g V (coefficientCup w hw v hv index h (s ⊗ₜ x)) := by
  intro a b c
  let h' : V a ⊓ V b ⊓ V c ≤ w ⁻¹ᵁ (U (index a) ⊓ U (index b) ⊓ U (index c)) :=
    inf_le_inf (inf_le_inf (h a) (h b)) (h c)
  let onTriple := weightedCoefficient (N := N) w hw v hv h' s
  have hab := weightedCoefficient_restrict w hw v hv s
    (U := U (index a) ⊓ U (index b)) (V := V a ⊓ V b) inf_le_left inf_le_left
    (inf_le_inf (h a) (h b)) h' (x (index a) (index b))
  have hbc := weightedCoefficient_restrict w hw v hv s
    (U := U (index b) ⊓ U (index c)) (V := V b ⊓ V c)
    (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    (inf_le_inf (h b) (h c)) h' (x (index b) (index c))
  have hac := weightedCoefficient_restrict w hw v hv s
    (U := U (index a) ⊓ U (index c)) (V := V a ⊓ V c)
    (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (inf_le_inf (h a) (h c)) h' (x (index a) (index c))
  simp only [coefficientCup_tmul]
  rw [hab, hbc, hac]
  exact (map_add onTriple _ _).symm.trans (congrArg onTriple (hx (index a) (index b) (index c)))

private theorem coefficientCup_coboundary (w : Y ⟶ X) (hw : w ≫ f = g)
    (v : Y ⟶ Z) (hv : v ≫ d = g) (index : J → I)
    (h : ∀ a, V a ≤ w ⁻¹ᵁ U (index a)) (s : RelativeSections d ⊤)
    {x : CoefficientOneCochain N f U} (hx : IsCoefficientCoboundary N f U x) :
    IsCoefficientCoboundary N g V (coefficientCup w hw v hv index h (s ⊗ₜ x)) := by
  obtain ⟨t, ht⟩ := hx
  refine ⟨fun a => weightedCoefficient w hw v hv (h a) s (t (index a)), fun a b => ?_⟩
  rw [coefficientCup_tmul, ht, map_sub]
  exact congrArg₂ (· - ·)
    (weightedCoefficient_restrict w hw v hv s inf_le_right inf_le_right (h b)
      (inf_le_inf (h a) (h b)) (t (index b))).symm
    (weightedCoefficient_restrict w hw v hv s inf_le_left inf_le_left (h a)
      (inf_le_inf (h a) (h b)) (t (index a))).symm

end CoefficientCup

theorem coefficientCechProduct_degreeOne_aux {S X Y P : Scheme.{u}} [IsAffine S]
    (N : Type u) [AddCommGroup N] [Module Γ(S, ⊤) N]
    (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g]
    [QuasiCompact f] [QuasiCompact g] [IsSeparated f] [IsSeparated g]
    (p : P ⟶ X) (q : P ⟶ Y) (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a)) :
    CoefficientCechProductDegreeOne N f g p q sq.w K L M left right hleft hright := by
  let R := Γ(S, ⊤)
  let leftCup := coefficientCup (N := N) p rfl q sq.w.symm left hleft
  let cupLeft := leftCup.comp
    (TensorProduct.comm R (CoefficientOneCochain N f K.U) (RelativeSections g ⊤)).toLinearMap
  let cupRight := coefficientCup (N := N) q sq.w.symm p rfl right hright
  have left_tmul (x : CoefficientOneCochain N f K.U) (s : RelativeSections g ⊤) :
      cupLeft (x ⊗ₜ[R] s) = leftCup (s ⊗ₜ[R] x) := by
    exact congrArg leftCup (TensorProduct.comm_tmul R _ _ x s)
  refine ⟨cupLeft, cupRight, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x s a b
    rw [left_tmul]
    exact (coefficientCup_tmul p rfl q sq.w.symm left hleft s x a b).trans
      (weightedCoefficient_apply p rfl q sq.w.symm _ s _)
  · intro s y a b
    exact (coefficientCup_tmul q sq.w.symm p rfl right hright s y a b).trans
      (weightedCoefficient_apply q sq.w.symm p rfl _ s _)
  · intro x s hx
    rw [left_tmul]
    exact coefficientCup_cocycle p rfl q sq.w.symm left hleft s hx
  · exact fun s y hy => coefficientCup_cocycle q sq.w.symm p rfl right hright s hy
  · intro x s hx
    rw [left_tmul]
    exact coefficientCup_coboundary p rfl q sq.w.symm left hleft s hx
  · exact fun s y hy => coefficientCup_coboundary q sq.w.symm p rfl right hright s hy
  · intro hf hg z hz
    obtain ⟨x, y, hx, hy, h⟩ := coefficientUnitDecomposition f g p q sq K L M left right
      hleft hright hf hg z hz
    have hx₁ : cupLeft (x ⊗ₜ[R] (1 : Γ(Y, ⊤))) = fun a b =>
        pullbackCoefficient N f (p ≫ f) p rfl (inf_le_inf (hleft a) (hleft b))
          (x (left a) (left b)) := by
      refine (left_tmul x (1 : Γ(Y, ⊤))).trans ?_
      funext a b
      exact (coefficientCup_tmul p rfl q sq.w.symm left hleft (1 : Γ(Y, ⊤)) x a b).trans
        ((weightedCoefficient_apply p rfl q sq.w.symm _ (1 : Γ(Y, ⊤)) _).trans
          (by rw [map_one, multiplyCoefficient_one]))
    have hy₁ : cupRight ((1 : Γ(X, ⊤)) ⊗ₜ[R] y) = fun a b =>
        pullbackCoefficient N g (p ≫ f) q sq.w.symm (inf_le_inf (hright a) (hright b))
          (y (right a) (right b)) := by
      funext a b
      exact (coefficientCup_tmul q sq.w.symm p rfl right hright (1 : Γ(X, ⊤)) y a b).trans
        ((weightedCoefficient_apply q sq.w.symm p rfl _ (1 : Γ(X, ⊤)) _).trans
          (by rw [map_one, multiplyCoefficient_one]))
    exact ⟨x, y, hx, hy, hx₁ ▸ hy₁ ▸ h⟩

#print axioms coefficientCechProduct_degreeOne_aux

#print axioms restrictCoefficient_tmul
#print axioms pullbackCoefficient_tmul
#print axioms multiplyCoefficient_tmul
#print axioms multiplyCoefficient_one
#print axioms weightedCoefficient
#print axioms weightedCoefficient_apply
#print axioms weightedCoefficient_restrict
#print axioms coefficientCup
#print axioms coefficientCup_tmul
#print axioms coefficientCup_cocycle
#print axioms coefficientCup_coboundary

#print axioms structureUnitDecomposition
#print axioms coefficientUnitDecomposition

#print axioms specBaseChange
#print axioms affineSectionPushout
#print axioms affineSectionTensorEquiv
#print axioms appLE_congr
#print axioms appLESquare
#print axioms appLE_top_comp
#print axioms chartMap
#print axioms affineSectionTensorEquiv_naturality
#print axioms affineSectionTensorEquiv_restrict
#print axioms squareZeroCoefficient
#print axioms squareZeroInsert
#print axioms squareZeroCoefficient_insert
#print axioms squareZeroCoefficient_naturality
#print axioms squareZeroInsert_naturality
#print axioms squareZeroSplit_naturality
#print axioms coefficientOppositeModule
#print axioms coefficientCentralScalar
#print axioms baseChangeCover
#print axioms IsSquareZeroBaseChange
#print axioms squareZeroBaseMap
#print axioms squareZeroBaseChange
#print axioms squareZeroBaseChange_isPullback
#print axioms squareZeroBaseChangeMap
#print axioms squareZeroBaseChangeMap_fst
#print axioms squareZeroBaseChangeMap_snd
#print axioms squareZeroBaseChange_product
#print axioms universalAppTop_baseChange
#print axioms squareZeroBaseChange_toBase_isPullback
#print axioms squareZeroBaseChange_universalAppTop
#print axioms squareZeroChartEquiv
#print axioms projectChart
#print axioms insertChart
#print axioms projectChart_insertChart
#print axioms chartSplit_restrict
#print axioms chartSplit_pullback
#print axioms baseChangeRefinement
#print axioms projectCochain
#print axioms insertCochain
#print axioms projectCochain_insertCochain
#print axioms projectCochain_refinedPullback
#print axioms projectCochain_cocycle
#print axioms insertCochain_cocycle
#print axioms projectCochain_coboundary
#print axioms projectProductDecomposition

end HodgeLean.Foundations.Library.Families.StructureCechProduct
