module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bCup

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

section Glue
variable {X : Scheme.{u}} {F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
  {α : (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf ⟶ F} (H : α.Coequifibered)
  (ε : F ⟶ (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf)

set_option backward.isDefEq.respectTransparency.types false in

def a3b4b_retractionCocone :
    Cocone (Scheme.AffineZariskiSite.toOpensFunctor X ⋙ X.presheaf.rightOp ⋙ Scheme.Spec) :=
  haveI : ((Scheme.AffineZariskiSite.relativeGluingData H).functor ⋙
      Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  (Cocone.precompose (Functor.whiskerRight (NatTrans.rightOp ε) Scheme.Spec)).obj
    (colimit.cocone (Scheme.AffineZariskiSite.relativeGluingData H).functor)

set_option backward.isDefEq.respectTransparency.types false in

def a3b4b_retractionSection : X ⟶ (Scheme.AffineZariskiSite.relativeGluingData H).glued :=
  (Scheme.AffineZariskiSite.isColimitCocone X).desc (a3b4b_retractionCocone H ε)

set_option backward.isDefEq.respectTransparency.types false in

theorem a3b4b_retractionSection_toBase (hε : α ≫ ε = 𝟙 _) :
    a3b4b_retractionSection H ε ≫ (Scheme.AffineZariskiSite.relativeGluingData H).toBase =
      𝟙 X := by
  have : ((Scheme.AffineZariskiSite.relativeGluingData H).functor ⋙
      Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  apply (Scheme.AffineZariskiSite.isColimitCocone X).hom_ext
  intro U
  rw [a3b4b_retractionSection]
  erw [Category.comp_id, (Scheme.AffineZariskiSite.isColimitCocone X).fac_assoc]
  simp only [a3b4b_retractionCocone, Cocone.precompose_obj_ι, NatTrans.comp_app,
    colimit.cocone_ι, Functor.whiskerRight_app, Category.assoc]
  erw [Scheme.Cover.RelativeGluingData.ι_toBase]
  change Spec.map (ε.app (Opposite.op U)) ≫ (Spec.map (α.app (Opposite.op U)) ≫
    (Scheme.AffineZariskiSite.restrictIsoSpec X).inv.app U) ≫ U.1.ι = U.2.fromSpec
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp]
  have : α.app (Opposite.op U) ≫ ε.app (Opposite.op U) = 𝟙 _ := by
    rw [← NatTrans.comp_app, hε, NatTrans.id_app]
  rw [this, Spec.map_id, Category.id_comp]
  simp only [Scheme.AffineZariskiSite.restrictIsoSpec_inv_app]
  exact IsAffineOpen.isoSpec_inv_ι _

end Glue

section Augmentation
open scoped TensorProduct
variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

def a3b4b_aug (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    a3b3_conormalAlg (KaehlerDifferential.ideal k A) →+* A :=
  Ideal.Quotient.lift _ ((Algebra.TensorProduct.lmul' k : A ⊗[k] A →ₐ[k] A).toRingHom.comp
      (SymmetricAlgebra.algebraMapInv (R := A ⊗[k] A)
        (M := (KaehlerDifferential.ideal k A).Cotangent)).toRingHom) (fun a ha => by
    have hle : (KaehlerDifferential.ideal k A).map
        (algebraMap (A ⊗[k] A) (SymmetricAlgebra (A ⊗[k] A)
          (KaehlerDifferential.ideal k A).Cotangent)) ≤
        RingHom.ker ((Algebra.TensorProduct.lmul' k : A ⊗[k] A →ₐ[k] A).toRingHom.comp
          (SymmetricAlgebra.algebraMapInv (R := A ⊗[k] A)
            (M := (KaehlerDifferential.ideal k A).Cotangent)).toRingHom) := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
      exact hb
    exact hle ha)

theorem a3b4b_aug_algebraMap (r : A ⊗[k] A) :
    a3b4b_aug k A (algebraMap (A ⊗[k] A) _ r) = Algebra.TensorProduct.lmul' k r := by
  rw [IsScalarTower.algebraMap_apply (A ⊗[k] A)
    (SymmetricAlgebra (A ⊗[k] A) (KaehlerDifferential.ideal k A).Cotangent)]
  change Algebra.TensorProduct.lmul' k (SymmetricAlgebra.algebraMapInv (algebraMap _ _ r)) = _
  rw [AlgHom.commutes]
  rfl

theorem a3b4b_aug_ι (x : KaehlerDifferential.ideal k A) :
    a3b4b_aug k A (a3b3_conormalι _ x) = 0 := by
  change Algebra.TensorProduct.lmul' k (SymmetricAlgebra.algebraMapInv
    (SymmetricAlgebra.ι _ _ ((KaehlerDifferential.ideal k A).toCotangent x))) = 0
  rw [SymmetricAlgebra.algebraMapInv_ι, map_zero]

theorem a3b4b_aug_includeLeft (a : A) :
    a3b4b_aug k A (algebraMap (A ⊗[k] A) _
      (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := A) a)) = a := by
  rw [a3b4b_aug_algebraMap]
  simp

theorem a3b4b_aug_natural (ρ : A →ₐ[k] B) :
    (a3b4b_aug k B).comp (a3b3_kaehlerConormalMap ρ) = ρ.toRingHom.comp (a3b4b_aug k A) := by
  apply a3b3_conormalAlg_ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, a3b3_kaehlerConormalMap, a3b3_conormalMap_algebraMap,
      a3b4b_aug_algebraMap]
    induction r using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  · intro x
    simp only [RingHom.comp_apply, a3b3_kaehlerConormalMap, a3b3_conormalMap_ι, a3b4b_aug_ι,
      map_zero]

end Augmentation

section Tangent
variable {k : Type u} [Field k] {Y : Scheme.{u}}

def a3b4b_tangentAug (p : Y ⟶ Spec (CommRingCat.of k)) :
    a3b3_tangentDiagram p ⟶ (Scheme.AffineZariskiSite.toOpensFunctor Y).op ⋙ Y.presheaf where
  app U := letI := (a3b2_fieldMap k Y p U.unop.1).toAlgebra
    CommRingCat.ofHom (a3b4b_aug k Γ(Y, U.unop.1))
  naturality U V f := by
    let := (a3b2_fieldMap k Y p U.unop.1).toAlgebra
    let := (a3b2_fieldMap k Y p V.unop.1).toAlgebra
    ext1
    exact a3b4b_aug_natural (A := Γ(Y, U.unop.1)) (B := Γ(Y, V.unop.1)) _

theorem a3b4b_tangentAug_retract (p : Y ⟶ Spec (CommRingCat.of k)) :
    a3b3_tangentDiagramMap p ≫ a3b4b_tangentAug p = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ?_)
  let := (a3b2_fieldMap k Y p U.unop.1).toAlgebra
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  exact a3b4b_aug_includeLeft (A := Γ(Y, U.unop.1)) a

def a3b4b_tangentZero (p : Y ⟶ Spec (CommRingCat.of k))
    (H : (a3b3_tangentDiagramMap p).Coequifibered) : Y ⟶ a3b3_tangentBundle p H :=
  a3b4b_retractionSection H (a3b4b_tangentAug p)

theorem a3b4b_tangentZero_proj (p : Y ⟶ Spec (CommRingCat.of k))
    (H : (a3b3_tangentDiagramMap p).Coequifibered) :
    a3b4b_tangentZero p H ≫ a3b3_tangentBundleProj p H = 𝟙 Y :=
  a3b4b_retractionSection_toBase H _ (a3b4b_tangentAug_retract p)

end Tangent

end HodgeLean.Adapters
