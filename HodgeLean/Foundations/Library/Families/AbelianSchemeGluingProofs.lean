module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.AbelianSchemeGluingDefs

public section

/-! # Affine-local data of a relative abelian scheme (H-mod A2u-1): proofs

Generic gluing of group schemes along a relative gluing datum over a locally directed open cover
(Mathlib `Scheme.Cover.RelativeGluingData`). For `T` over `S`, morphisms `T ⟶ X` into the glued
scheme correspond to families of morphisms from the restrictions `T ×_S U` into the pieces `X_U`
that are compatible with the transition maps (`homEquivCompat`). When the transitions respect unit
and multiplication, the compatible families form a subgroup of the product of the pieces'
morphism groups (`compat`), natural in `T`, so `X` represents a presheaf of groups and is a group
object (Mathlib `GrpObj.ofRepresentableBy`). Smoothness, properness and geometric integrality of
the glued structure map are local at the target.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.AbelianSchemeGluingProofs

universe u

variable {S : Scheme.{u}} {𝒰 : S.OpenCover} [Category 𝒰.I₀] [𝒰.LocallyDirected]
  [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀] (d : 𝒰.RelativeGluingData)

variable (𝒰) in
/-- The restriction `T ×_S U` of an object `T` over `S` to a member `U` of the cover, over `U`. -/
abbrev resObj (T : Over S) (U : 𝒰.I₀) : Over (𝒰.functorOfLocallyDirected.obj U) :=
  Over.mk (pullback.snd T.hom (𝒰.f U))

variable (𝒰) in
/-- The transition `T ×_S U ⟶ T ×_S V` of restrictions for `U ⟶ V`. -/
abbrev resTransMap (T : Over S) {U V : 𝒰.I₀} (h : U ⟶ V) :
    pullback T.hom (𝒰.f U) ⟶ pullback T.hom (𝒰.f V) :=
  pullback.map T.hom (𝒰.f U) T.hom (𝒰.f V) (𝟙 _) (𝒰.trans h) (𝟙 _) (by simp) (by simp)

/-- The restriction of a morphism into the glued scheme to the piece over `U`. -/
def res {T : Over S} (a : T ⟶ Over.mk d.toBase) (U : 𝒰.I₀) :
    resObj 𝒰 T U ⟶ Over.mk (d.natTrans.app U) :=
  Over.homMk ((d.isPullback_natTrans_ι_toBase U).lift (pullback.snd T.hom (𝒰.f U))
    (pullback.fst T.hom (𝒰.f U) ≫ a.left) (by
      rw [Category.assoc, show a.left ≫ d.toBase = T.hom from Over.w a]
      exact pullback.condition.symm))
    ((d.isPullback_natTrans_ι_toBase U).lift_fst _ _ _)

@[reassoc]
theorem res_left_natTrans {T : Over S} (a : T ⟶ Over.mk d.toBase) (U : 𝒰.I₀) :
    (res d a U).left ≫ d.natTrans.app U = pullback.snd T.hom (𝒰.f U) :=
  (d.isPullback_natTrans_ι_toBase U).lift_fst _ _ _

@[reassoc]
theorem res_left_ι {T : Over S} (a : T ⟶ Over.mk d.toBase) (U : 𝒰.I₀) :
    (res d a U).left ≫ colimit.ι d.functor U = pullback.fst T.hom (𝒰.f U) ≫ a.left :=
  (d.isPullback_natTrans_ι_toBase U).lift_snd _ _ _

theorem fst_comp_eq_of_res {T : Over S} {a b : T ⟶ Over.mk d.toBase}
    (h : ∀ U, res d a U = res d b U) (U : 𝒰.I₀) :
    pullback.fst T.hom (𝒰.f U) ≫ a.left = pullback.fst T.hom (𝒰.f U) ≫ b.left := by
  rw [← res_left_ι, h U, res_left_ι]

theorem hom_ext_of_res {T : Over S} {a b : T ⟶ Over.mk d.toBase}
    (h : ∀ U, res d a U = res d b U) : a = b :=
  Over.OverMorphism.ext
    (Scheme.Cover.hom_ext (𝒰.pullback₁ T.hom) _ _ fun U ↦ fst_comp_eq_of_res d h U)

theorem res_compat {T : Over S} (a : T ⟶ Over.mk d.toBase) {U V : 𝒰.I₀} (h : U ⟶ V) :
    resTransMap 𝒰 T h ≫ (res d a V).left = (res d a U).left ≫ d.functor.map h := by
  apply (d.isPullback_natTrans_ι_toBase V).hom_ext
  · rw [Category.assoc, res_left_natTrans, Category.assoc, d.natTrans.naturality,
      res_left_natTrans_assoc]
    exact pullback.lift_snd _ _ _
  · rw [Category.assoc, res_left_ι, Category.assoc, colimit.w, res_left_ι]
    simp

theorem glue_cond {T : Over S} (φ : ∀ U, resObj 𝒰 T U ⟶ Over.mk (d.natTrans.app U))
    (hφ : ∀ (U V : 𝒰.I₀) (h : U ⟶ V),
      resTransMap 𝒰 T h ≫ (φ V).left = (φ U).left ≫ d.functor.map h) {U V : 𝒰.I₀} (h : U ⟶ V) :
    resTransMap 𝒰 T h ≫ (φ V).left ≫ colimit.ι d.functor V = (φ U).left ≫ colimit.ι d.functor U := by
  rw [reassoc_of% (hφ U V h), colimit.w]

theorem glue_w {T : Over S} (φ : ∀ U, resObj 𝒰 T U ⟶ Over.mk (d.natTrans.app U)) (U : 𝒰.I₀) :
    ((φ U).left ≫ colimit.ι d.functor U) ≫ d.toBase = pullback.fst T.hom (𝒰.f U) ≫ T.hom := by
  have hw : (φ U).left ≫ d.natTrans.app U = pullback.snd T.hom (𝒰.f U) := Over.w (φ U)
  calc ((φ U).left ≫ colimit.ι d.functor U) ≫ d.toBase
      = (φ U).left ≫ (colimit.ι d.functor U ≫ d.toBase) := Category.assoc _ _ _
    _ = (φ U).left ≫ (d.natTrans.app U ≫ 𝒰.f U) := congrArg ((φ U).left ≫ ·) (d.ι_toBase U)
    _ = ((φ U).left ≫ d.natTrans.app U) ≫ 𝒰.f U := (Category.assoc _ _ _).symm
    _ = pullback.snd T.hom (𝒰.f U) ≫ 𝒰.f U := congrArg (· ≫ 𝒰.f U) hw
    _ = pullback.fst T.hom (𝒰.f U) ≫ T.hom := pullback.condition.symm

/-- Glue a compatible family of morphisms into the pieces to a morphism into the glued scheme. -/
def glue {T : Over S} (φ : ∀ U, resObj 𝒰 T U ⟶ Over.mk (d.natTrans.app U))
    (hφ : ∀ (U V : 𝒰.I₀) (h : U ⟶ V),
      resTransMap 𝒰 T h ≫ (φ V).left = (φ U).left ≫ d.functor.map h) :
    T ⟶ Over.mk d.toBase :=
  Scheme.OpenCover.glueMorphismsOverOfLocallyDirected (𝒰.pullback₁ T.hom)
    (fun U ↦ (φ U).left ≫ colimit.ι d.functor U)
    (fun h ↦ glue_cond d φ hφ h)
    (fun U ↦ glue_w d φ U)

theorem res_glue {T : Over S} (φ : ∀ U, resObj 𝒰 T U ⟶ Over.mk (d.natTrans.app U))
    (hφ : ∀ (U V : 𝒰.I₀) (h : U ⟶ V),
      resTransMap 𝒰 T h ≫ (φ V).left = (φ U).left ≫ d.functor.map h)
    (U : 𝒰.I₀) : res d (glue d φ hφ) U = φ U := by
  apply Over.OverMorphism.ext
  apply (d.isPullback_natTrans_ι_toBase U).hom_ext
  · rw [res_left_natTrans]
    exact (Over.w (φ U)).symm
  · rw [res_left_ι]
    exact Scheme.OpenCover.map_glueMorphismsOverOfLocallyDirected_left (𝒰.pullback₁ T.hom) _ _ _ U

theorem glue_res {T : Over S} (a : T ⟶ Over.mk d.toBase) :
    glue d (fun U ↦ res d a U) (fun _ _ h ↦ res_compat d a h) = a :=
  hom_ext_of_res d fun U ↦ res_glue d _ _ U

variable (𝒰) in
/-- The morphism of restrictions induced by a morphism `T' ⟶ T` over `S`. -/
def resMap {T' T : Over S} (f : T' ⟶ T) (U : 𝒰.I₀) : resObj 𝒰 T' U ⟶ resObj 𝒰 T U :=
  Over.homMk (pullback.map T'.hom (𝒰.f U) T.hom (𝒰.f U) f.left (𝟙 _) (𝟙 _) (by simp) (by simp))
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

theorem resMap_left_fst {T' T : Over S} (f : T' ⟶ T) (U : 𝒰.I₀) :
    (resMap 𝒰 f U).left ≫ pullback.fst T.hom (𝒰.f U) = pullback.fst T'.hom (𝒰.f U) ≫ f.left :=
  pullback.lift_fst _ _ _

theorem resMap_left_snd {T' T : Over S} (f : T' ⟶ T) (U : 𝒰.I₀) :
    (resMap 𝒰 f U).left ≫ pullback.snd T.hom (𝒰.f U) = pullback.snd T'.hom (𝒰.f U) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem resTransMap_fst (T : Over S) {U V : 𝒰.I₀} (h : U ⟶ V) :
    resTransMap 𝒰 T h ≫ pullback.fst T.hom (𝒰.f V) = pullback.fst T.hom (𝒰.f U) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem resTransMap_snd (T : Over S) {U V : 𝒰.I₀} (h : U ⟶ V) :
    resTransMap 𝒰 T h ≫ pullback.snd T.hom (𝒰.f V) = pullback.snd T.hom (𝒰.f U) ≫ 𝒰.trans h :=
  pullback.lift_snd _ _ _

theorem resMap_id (T : Over S) (U : 𝒰.I₀) : resMap 𝒰 (𝟙 T) U = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (resMap_left_fst (𝟙 T) U).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (resMap_left_snd (𝟙 T) U).trans (Category.id_comp _).symm

theorem resMap_comp {T'' T' T : Over S} (g : T'' ⟶ T') (f : T' ⟶ T) (U : 𝒰.I₀) :
    resMap 𝒰 (g ≫ f) U = resMap 𝒰 g U ≫ resMap 𝒰 f U := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact calc (resMap 𝒰 (g ≫ f) U).left ≫ pullback.fst T.hom (𝒰.f U)
        = pullback.fst T''.hom (𝒰.f U) ≫ (g ≫ f).left := resMap_left_fst (g ≫ f) U
      _ = (pullback.fst T''.hom (𝒰.f U) ≫ g.left) ≫ f.left := (Category.assoc _ _ _).symm
      _ = ((resMap 𝒰 g U).left ≫ pullback.fst T'.hom (𝒰.f U)) ≫ f.left :=
          congrArg (· ≫ f.left) (resMap_left_fst g U).symm
      _ = (resMap 𝒰 g U).left ≫ (pullback.fst T'.hom (𝒰.f U) ≫ f.left) := Category.assoc _ _ _
      _ = (resMap 𝒰 g U).left ≫ ((resMap 𝒰 f U).left ≫ pullback.fst T.hom (𝒰.f U)) :=
          congrArg ((resMap 𝒰 g U).left ≫ ·) (resMap_left_fst f U).symm
      _ = (resMap 𝒰 g U ≫ resMap 𝒰 f U).left ≫ pullback.fst T.hom (𝒰.f U) :=
          (Category.assoc _ _ _).symm
  · exact calc (resMap 𝒰 (g ≫ f) U).left ≫ pullback.snd T.hom (𝒰.f U)
        = pullback.snd T''.hom (𝒰.f U) := resMap_left_snd (g ≫ f) U
      _ = (resMap 𝒰 g U).left ≫ pullback.snd T'.hom (𝒰.f U) := (resMap_left_snd g U).symm
      _ = (resMap 𝒰 g U).left ≫ ((resMap 𝒰 f U).left ≫ pullback.snd T.hom (𝒰.f U)) :=
          congrArg ((resMap 𝒰 g U).left ≫ ·) (resMap_left_snd f U).symm
      _ = (resMap 𝒰 g U ≫ resMap 𝒰 f U).left ≫ pullback.snd T.hom (𝒰.f U) :=
          (Category.assoc _ _ _).symm

theorem resMap_trans {T' T : Over S} (f : T' ⟶ T) {U V : 𝒰.I₀} (h : U ⟶ V) :
    resTransMap 𝒰 T' h ≫ (resMap 𝒰 f V).left =
      (resMap 𝒰 f U).left ≫ resTransMap 𝒰 T h := by
  apply pullback.hom_ext
  · exact calc (resTransMap 𝒰 T' h ≫ (resMap 𝒰 f V).left) ≫ pullback.fst T.hom (𝒰.f V)
        = resTransMap 𝒰 T' h ≫ ((resMap 𝒰 f V).left ≫ pullback.fst T.hom (𝒰.f V)) :=
          Category.assoc _ _ _
      _ = resTransMap 𝒰 T' h ≫ (pullback.fst T'.hom (𝒰.f V) ≫ f.left) :=
          congrArg (resTransMap 𝒰 T' h ≫ ·) (resMap_left_fst f V)
      _ = (resTransMap 𝒰 T' h ≫ pullback.fst T'.hom (𝒰.f V)) ≫ f.left :=
          (Category.assoc _ _ _).symm
      _ = pullback.fst T'.hom (𝒰.f U) ≫ f.left := congrArg (· ≫ f.left) (resTransMap_fst T' h)
      _ = (resMap 𝒰 f U).left ≫ pullback.fst T.hom (𝒰.f U) := (resMap_left_fst f U).symm
      _ = (resMap 𝒰 f U).left ≫ (resTransMap 𝒰 T h ≫ pullback.fst T.hom (𝒰.f V)) :=
          congrArg ((resMap 𝒰 f U).left ≫ ·) (resTransMap_fst T h).symm
      _ = ((resMap 𝒰 f U).left ≫ resTransMap 𝒰 T h) ≫ pullback.fst T.hom (𝒰.f V) :=
          (Category.assoc _ _ _).symm
  · exact calc (resTransMap 𝒰 T' h ≫ (resMap 𝒰 f V).left) ≫ pullback.snd T.hom (𝒰.f V)
        = resTransMap 𝒰 T' h ≫ ((resMap 𝒰 f V).left ≫ pullback.snd T.hom (𝒰.f V)) :=
          Category.assoc _ _ _
      _ = resTransMap 𝒰 T' h ≫ pullback.snd T'.hom (𝒰.f V) :=
          congrArg (resTransMap 𝒰 T' h ≫ ·) (resMap_left_snd f V)
      _ = pullback.snd T'.hom (𝒰.f U) ≫ 𝒰.trans h := resTransMap_snd T' h
      _ = ((resMap 𝒰 f U).left ≫ pullback.snd T.hom (𝒰.f U)) ≫ 𝒰.trans h :=
          congrArg (· ≫ 𝒰.trans h) (resMap_left_snd f U).symm
      _ = (resMap 𝒰 f U).left ≫ (pullback.snd T.hom (𝒰.f U) ≫ 𝒰.trans h) := Category.assoc _ _ _
      _ = (resMap 𝒰 f U).left ≫ (resTransMap 𝒰 T h ≫ pullback.snd T.hom (𝒰.f V)) :=
          congrArg ((resMap 𝒰 f U).left ≫ ·) (resTransMap_snd T h).symm
      _ = ((resMap 𝒰 f U).left ≫ resTransMap 𝒰 T h) ≫ pullback.snd T.hom (𝒰.f V) :=
          (Category.assoc _ _ _).symm

theorem res_comp {T' T : Over S} (f : T' ⟶ T) (a : T ⟶ Over.mk d.toBase) (U : 𝒰.I₀) :
    res d (f ≫ a) U = resMap 𝒰 f U ≫ res d a U := by
  apply Over.OverMorphism.ext
  apply (d.isPullback_natTrans_ι_toBase U).hom_ext
  · exact (res_left_natTrans d _ U).trans ((resMap_left_snd f U).symm.trans
      ((congrArg ((resMap 𝒰 f U).left ≫ ·) (res_left_natTrans d a U).symm).trans
        (Category.assoc _ _ _).symm))
  · exact calc (res d (f ≫ a) U).left ≫ colimit.ι d.functor U
        = pullback.fst T'.hom (𝒰.f U) ≫ (f ≫ a).left := res_left_ι d _ U
      _ = (pullback.fst T'.hom (𝒰.f U) ≫ f.left) ≫ a.left := (Category.assoc _ _ _).symm
      _ = ((resMap 𝒰 f U).left ≫ pullback.fst T.hom (𝒰.f U)) ≫ a.left :=
          congrArg (· ≫ a.left) (resMap_left_fst f U).symm
      _ = (resMap 𝒰 f U).left ≫ (pullback.fst T.hom (𝒰.f U) ≫ a.left) := Category.assoc _ _ _
      _ = (resMap 𝒰 f U).left ≫ ((res d a U).left ≫ colimit.ι d.functor U) :=
          congrArg ((resMap 𝒰 f U).left ≫ ·) (res_left_ι d a U).symm
      _ = (resMap 𝒰 f U ≫ res d a U).left ≫ colimit.ι d.functor U := (Category.assoc _ _ _).symm

theorem lift_comp_map {C : Type*} [Category C] [HasPullbacks C] {X Y Z X' Y' Z' W : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z') (i₁ : X ⟶ X') (i₂ : Y ⟶ Y')
    (i₃ : Z ⟶ Z') (e₁ : f ≫ i₃ = i₁ ≫ f') (e₂ : g ≫ i₃ = i₂ ≫ g') (a : W ⟶ X) (b : W ⟶ Y)
    (w : a ≫ f = b ≫ g) (w' : (a ≫ i₁) ≫ f' = (b ≫ i₂) ≫ g') :
    pullback.lift a b w ≫ pullback.map f g f' g' i₁ i₂ i₃ e₁ e₂ =
      pullback.lift (a ≫ i₁) (b ≫ i₂) w' := by
  apply pullback.hom_ext <;> simp

section Group

variable [∀ U, GrpObj (Over.mk (d.natTrans.app U))]

/-- The transition maps of `d` respect unit and multiplication of the pieces. -/
structure TransitionsHom : Prop where
  one : ∀ {U V : 𝒰.I₀} (h : U ⟶ V),
    (η[Over.mk (d.natTrans.app U)]).left ≫ d.functor.map h =
      𝒰.trans h ≫ (η[Over.mk (d.natTrans.app V)]).left
  mul : ∀ {U V : 𝒰.I₀} (h : U ⟶ V),
    (μ[Over.mk (d.natTrans.app U)]).left ≫ d.functor.map h =
      pullback.map _ _ _ _ (d.functor.map h) (d.functor.map h) (𝒰.trans h)
        (d.natTrans.naturality h).symm (d.natTrans.naturality h).symm ≫
        (μ[Over.mk (d.natTrans.app V)]).left

variable {d}

/-- Composition with the transition map `X_U ⟶ X_V`, on morphisms into the pieces. -/
def transHom (hT : TransitionsHom d) {U V : 𝒰.I₀} (h : U ⟶ V)
    (W : Over (𝒰.functorOfLocallyDirected.obj U)) :
    (W ⟶ Over.mk (d.natTrans.app U)) →*
      ((Over.mk (W.hom ≫ 𝒰.functorOfLocallyDirected.map h) :
        Over (𝒰.functorOfLocallyDirected.obj V)) ⟶ Over.mk (d.natTrans.app V)) where
  toFun x := Over.homMk (x.left ≫ d.functor.map h) (by
    change (x.left ≫ d.functor.map h) ≫ d.natTrans.app V =
      W.hom ≫ 𝒰.functorOfLocallyDirected.map h
    rw [Category.assoc, d.natTrans.naturality, ← Category.assoc]
    congr 1
    exact Over.w x)
  map_one' := by
    apply Over.OverMorphism.ext
    simp only [Over.homMk_left, CategoryTheory.Hom.one_def, Over.comp_left, Over.toUnit_left,
      Over.mk_hom, Category.assoc, hT.one h, Scheme.Cover.functorOfLocallyDirected_map]
    exact (Category.assoc _ _ _).symm
  map_mul' x y := by
    apply Over.OverMorphism.ext
    simp only [Over.homMk_left, CategoryTheory.Hom.mul_def, Over.comp_left, Over.lift_left,
      Over.mk_hom, Category.assoc]
    rw [hT.mul h]
    refine (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (μ[Over.mk (d.natTrans.app V)]).left) ?_)
    exact lift_comp_map _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The transition of restrictions `T ×_S U ⟶ T ×_S V`, as a morphism over `V`. -/
def resTrans (T : Over S) {U V : 𝒰.I₀} (h : U ⟶ V) :
    (Over.mk ((resObj 𝒰 T U).hom ≫ 𝒰.functorOfLocallyDirected.map h) :
      Over (𝒰.functorOfLocallyDirected.obj V)) ⟶ resObj 𝒰 T V :=
  Over.homMk (resTransMap 𝒰 T h) (resTransMap_snd T h)

theorem compat_iff (hT : TransitionsHom d) (T : Over S)
    (φ : ∀ U, resObj 𝒰 T U ⟶ Over.mk (d.natTrans.app U)) {U V : 𝒰.I₀} (h : U ⟶ V) :
    resTransMap 𝒰 T h ≫ (φ V).left = (φ U).left ≫ d.functor.map h ↔
      resTrans T h ≫ φ V = transHom hT h (resObj 𝒰 T U) (φ U) :=
  ⟨fun H ↦ Over.OverMorphism.ext H, fun H ↦ congrArg CommaMorphism.left H⟩

variable (d) in
/-- The compatible families of morphisms from the restrictions of `T` into the pieces. -/
def compat (hT : TransitionsHom d) (T : Over S) :
    Subgroup (∀ U, resObj 𝒰 T U ⟶ Over.mk (d.natTrans.app U)) where
  carrier := {φ | ∀ (U V : 𝒰.I₀) (h : U ⟶ V),
    resTransMap 𝒰 T h ≫ (φ V).left = (φ U).left ≫ d.functor.map h}
  mul_mem' {φ ψ} hφ hψ U V h := by
    have h1 := (compat_iff hT T φ h).1 (hφ U V h)
    have h2 := (compat_iff hT T ψ h).1 (hψ U V h)
    refine (compat_iff hT T (φ * ψ) h).2 ?_
    change resTrans T h ≫ (φ V * ψ V) = transHom hT h (resObj 𝒰 T U) (φ U * ψ U)
    rw [MonObj.comp_mul, h1, h2, map_mul]
  one_mem' U V h := by
    refine (compat_iff hT T 1 h).2 ?_
    change resTrans T h ≫ (1 : resObj 𝒰 T V ⟶ Over.mk (d.natTrans.app V)) =
      transHom hT h (resObj 𝒰 T U) 1
    rw [MonObj.comp_one, map_one]
  inv_mem' {φ} hφ U V h := by
    have h1 := (compat_iff hT T φ h).1 (hφ U V h)
    refine (compat_iff hT T φ⁻¹ h).2 ?_
    change resTrans T h ≫ (φ V)⁻¹ = transHom hT h (resObj 𝒰 T U) (φ U)⁻¹
    rw [GrpObj.comp_inv, h1, map_inv]

theorem mem_compat {hT : TransitionsHom d} {T : Over S}
    {φ : ∀ U, resObj 𝒰 T U ⟶ Over.mk (d.natTrans.app U)} (hφ : φ ∈ compat d hT T)
    {U V : 𝒰.I₀} (h : U ⟶ V) :
    resTransMap 𝒰 T h ≫ (φ V).left = (φ U).left ≫ d.functor.map h :=
  hφ U V h

/-- Precomposition with the restrictions of `T' ⟶ T`, on compatible families. -/
def compatMap (hT : TransitionsHom d) {T' T : Over S} (f : T' ⟶ T) :
    compat d hT T →* compat d hT T' where
  toFun φ := ⟨fun U ↦ resMap 𝒰 f U ≫ φ.1 U, fun U V h ↦ by
    have hφ := mem_compat φ.2 h
    change resTransMap 𝒰 T' h ≫ (resMap 𝒰 f V).left ≫ (φ.1 V).left =
      ((resMap 𝒰 f U).left ≫ (φ.1 U).left) ≫ d.functor.map h
    rw [← Category.assoc, resMap_trans, Category.assoc, hφ, Category.assoc]⟩
  map_one' := Subtype.ext (funext fun U ↦ MonObj.comp_one (resMap 𝒰 f U))
  map_mul' φ ψ := Subtype.ext (funext fun U ↦ MonObj.comp_mul (resMap 𝒰 f U) (φ.1 U) (ψ.1 U))

variable (d) in
/-- The presheaf of groups of compatible families. -/
def presheaf (hT : TransitionsHom d) : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (compat d hT T.unop)
  map f := GrpCat.ofHom (compatMap hT f.unop)
  map_id T := GrpCat.hom_ext (MonoidHom.ext fun φ ↦ Subtype.ext (funext fun U ↦ by
    change resMap 𝒰 (𝟙 T.unop) U ≫ φ.1 U = φ.1 U
    rw [resMap_id, Category.id_comp]))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun φ ↦ Subtype.ext (funext fun U ↦ by
    change resMap 𝒰 (g.unop ≫ f.unop) U ≫ φ.1 U =
      resMap 𝒰 g.unop U ≫ resMap 𝒰 f.unop U ≫ φ.1 U
    rw [resMap_comp, Category.assoc]))

variable (d) in
/-- Morphisms into the glued scheme are the compatible families. -/
def homEquivCompat (hT : TransitionsHom d) (T : Over S) :
    (T ⟶ Over.mk d.toBase) ≃ compat d hT T where
  toFun a := ⟨fun U ↦ res d a U, fun _ _ h ↦ res_compat d a h⟩
  invFun φ := glue d φ.1 (fun _ _ h ↦ mem_compat φ.2 h)
  left_inv a := glue_res d a
  right_inv φ := Subtype.ext (funext fun U ↦ res_glue d _ _ U)

variable (d) in
/-- The glued scheme represents the presheaf of compatible families. -/
def representableBy (hT : TransitionsHom d) :
    (presheaf d hT ⋙ forget GrpCat).RepresentableBy (Over.mk d.toBase) where
  homEquiv {T} := homEquivCompat d hT T
  homEquiv_comp f a := Subtype.ext (funext fun U ↦ res_comp d f a U)

variable (d) in
/-- The group law of the glued scheme. -/
abbrev grpObj (hT : TransitionsHom d) : GrpObj (Over.mk d.toBase) :=
  GrpObj.ofRepresentableBy (Over.mk d.toBase) (presheaf d hT) (representableBy d hT)

theorem homEquivCompat_mul (hT : TransitionsHom d) {T : Over S} (a b : T ⟶ Over.mk d.toBase) :
    letI := grpObj d hT
    homEquivCompat d hT T (a * b) = homEquivCompat d hT T a * homEquivCompat d hT T b := by
  letI := grpObj d hT
  exact ((yonedaGrpObjIsoOfRepresentableBy (Over.mk d.toBase) (presheaf d hT)
    (representableBy d hT)).hom.app (Opposite.op T)).hom.map_mul a b

theorem res_mul (hT : TransitionsHom d) {T : Over S} (a b : T ⟶ Over.mk d.toBase) (U : 𝒰.I₀) :
    letI := grpObj d hT
    res d (a * b) U = res d a U * res d b U := by
  letI := grpObj d hT
  exact congrArg (fun φ : compat d hT T ↦ φ.1 U) (homEquivCompat_mul hT a b)

theorem isCommMonObj (hT : TransitionsHom d) [∀ U, IsCommMonObj (Over.mk (d.natTrans.app U))] :
    letI := grpObj d hT
    IsCommMonObj (Over.mk d.toBase) := by
  letI := grpObj d hT
  rw [isCommMonObj_iff_isMulCommutative]
  intro T
  refine ⟨⟨fun a b ↦ hom_ext_of_res d fun U ↦ ?_⟩⟩
  exact (res_mul hT a b U).trans ((mul_comm (res d a U) (res d b U)).trans (res_mul hT b a U).symm)

/-- A morphism into a piece, extended to a morphism into the glued scheme. -/
def extend {U : 𝒰.I₀} {W : Over (𝒰.functorOfLocallyDirected.obj U)}
    (x : W ⟶ Over.mk (d.natTrans.app U)) :
    (Over.mk (W.hom ≫ 𝒰.f U) : Over S) ⟶ Over.mk d.toBase :=
  Over.homMk (x.left ≫ colimit.ι d.functor U) (by
    have hw : x.left ≫ d.natTrans.app U = W.hom := Over.w x
    change (x.left ≫ colimit.ι d.functor U) ≫ d.toBase = W.hom ≫ 𝒰.f U
    exact (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·) (d.ι_toBase U)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ 𝒰.f U) hw))))

/-- The restriction of `W ≫ 𝒰.f U` back to `U` maps to `W` by the first projection. -/
def resProj {U : 𝒰.I₀} (W : Over (𝒰.functorOfLocallyDirected.obj U)) :
    resObj 𝒰 (Over.mk (W.hom ≫ 𝒰.f U)) U ⟶ W :=
  Over.homMk (pullback.fst (W.hom ≫ 𝒰.f U) (𝒰.f U)) ((cancel_mono (𝒰.f U)).1 (by
    change (pullback.fst (W.hom ≫ 𝒰.f U) (𝒰.f U) ≫ W.hom) ≫ 𝒰.f U =
      pullback.snd (W.hom ≫ 𝒰.f U) (𝒰.f U) ≫ 𝒰.f U
    exact (Category.assoc _ _ _).trans pullback.condition))

theorem res_extend {U : 𝒰.I₀} {W : Over (𝒰.functorOfLocallyDirected.obj U)}
    (x : W ⟶ Over.mk (d.natTrans.app U)) : res d (extend x) U = resProj W ≫ x := by
  apply Over.OverMorphism.ext
  apply (d.isPullback_natTrans_ι_toBase U).hom_ext
  · have hw : x.left ≫ d.natTrans.app U = W.hom := Over.w x
    exact (res_left_natTrans d _ U).trans ((Over.w (resProj W)).symm.trans
      ((congrArg ((resProj W).left ≫ ·) hw.symm).trans (Category.assoc _ _ _).symm))
  · exact (res_left_ι d _ U).trans (Category.assoc _ _ _).symm

theorem eq_of_res_eq {U : 𝒰.I₀} {W : Over (𝒰.functorOfLocallyDirected.obj U)}
    {c₁ c₂ : (Over.mk (W.hom ≫ 𝒰.f U) : Over S) ⟶ Over.mk d.toBase}
    (h : res d c₁ U = res d c₂ U) : c₁ = c₂ := by
  apply Over.OverMorphism.ext
  have hL : 𝟙 W.left ≫ W.hom ≫ 𝒰.f U = W.hom ≫ 𝒰.f U := Category.id_comp _
  have hs : pullback.lift (𝟙 W.left) W.hom hL ≫ pullback.fst (W.hom ≫ 𝒰.f U) (𝒰.f U) =
      𝟙 W.left := pullback.lift_fst _ _ _
  have e₁ := res_left_ι d c₁ U
  have e₂ := res_left_ι d c₂ U
  rw [h] at e₁
  have e : pullback.fst (W.hom ≫ 𝒰.f U) (𝒰.f U) ≫ c₁.left =
      pullback.fst (W.hom ≫ 𝒰.f U) (𝒰.f U) ≫ c₂.left := e₁.symm.trans e₂
  exact ((Category.id_comp _).symm.trans (congrArg (· ≫ c₁.left) hs.symm)).trans
    ((Category.assoc _ _ _).trans ((congrArg (pullback.lift (𝟙 W.left) W.hom hL ≫ ·) e).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c₂.left) hs).trans
        (Category.id_comp _)))))

theorem extend_mul (hT : TransitionsHom d) {U : 𝒰.I₀} {W : Over (𝒰.functorOfLocallyDirected.obj U)}
    (x y : W ⟶ Over.mk (d.natTrans.app U)) :
    letI := grpObj d hT
    extend (x * y) = extend x * extend y := by
  letI := grpObj d hT
  exact eq_of_res_eq ((res_extend (x * y)).trans ((MonObj.comp_mul _ _ _).trans
    ((congrArg₂ (· * ·) (res_extend x).symm (res_extend y).symm).trans (res_mul hT _ _ U).symm)))

theorem mul_left_ι (hT : TransitionsHom d) (U : 𝒰.I₀) :
    letI := grpObj d hT
    (μ[Over.mk (d.natTrans.app U)]).left ≫ colimit.ι d.functor U =
      pullback.map _ _ _ _ (colimit.ι d.functor U) (colimit.ι d.functor U) (𝒰.f U)
        (d.isPullback_natTrans_ι_toBase U).w (d.isPullback_natTrans_ι_toBase U).w ≫
        (μ[Over.mk d.toBase]).left := by
  letI := grpObj d hT
  have h := congrArg CommaMorphism.left
    ((congrArg extend (MonObj.mul_eq_mul (M := Over.mk (d.natTrans.app U)))).trans
      (extend_mul hT (fst (Over.mk (d.natTrans.app U)) (Over.mk (d.natTrans.app U)))
        (snd (Over.mk (d.natTrans.app U)) (Over.mk (d.natTrans.app U)))))
  exact h

end Group

/-- A property local at the target holds for the glued structure map if it holds on the pieces. -/
theorem prop_toBase {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    (H : ∀ U, P (d.natTrans.app U)) : P d.toBase := by
  refine IsZariskiLocalAtTarget.of_openCover 𝒰 fun U ↦ ?_
  have hpb := (d.isPullback_natTrans_ι_toBase U).flip
  have h1 : P (hpb.isoPullback.inv ≫ d.natTrans.app U) :=
    (P.cancel_left_of_respectsIso _ _).2 (H U)
  exact Eq.mp (congrArg (fun g ↦ P g) hpb.isoPullback_inv_snd) h1

theorem isClosedUnderIsomorphisms_isIntegral :
    ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) IsIntegral :=
  ⟨fun e hX ↦ @IsIntegral.of_isIso _ _ hX e.hom _⟩

end HodgeLean.Foundations.Library.Families.AbelianSchemeGluingProofs

namespace HodgeLean.Foundations.Library.Families

open AbelianSchemeGluingProofs

theorem AffineLocalAbelianData.exists_grpObj_aux {S : Scheme.{0}} (D : AffineLocalAbelianData S) :
    ∃ (G : GrpObj (Over.mk D.glue.toBase)), letI := G; IsCommMonObj (Over.mk D.glue.toBase) ∧
      ∀ U, letI := G; letI := D.group U;
        (μ[Over.mk (D.glue.natTrans.app U)]).left ≫ colimit.ι D.glue.functor U =
          pullback.map _ _ _ _ (colimit.ι D.glue.functor U) (colimit.ι D.glue.functor U) (U.1.ι)
            (D.glue.isPullback_natTrans_ι_toBase U).w (D.glue.isPullback_natTrans_ι_toBase U).w ≫
            (μ[Over.mk D.glue.toBase]).left := by
  letI : ∀ U, GrpObj (Over.mk (D.glue.natTrans.app U)) := D.group
  haveI : ∀ U, IsCommMonObj (Over.mk (D.glue.natTrans.app U)) := D.commutative
  have hT : TransitionsHom D.glue := ⟨fun h ↦ D.one_transition h, fun h ↦ D.mul_transition h⟩
  exact ⟨grpObj D.glue hT, isCommMonObj hT, fun U ↦ mul_left_ι hT U⟩

theorem AffineLocalAbelianData.exists_relativeAbelianScheme_aux {S : Scheme.{0}}
    (D : AffineLocalAbelianData S) :
    ∃ A : RelativeAbelianScheme S, Nonempty (A.total ≅ Over.mk D.glue.toBase) := by
  obtain ⟨G, hG, -⟩ := D.exists_grpObj_aux
  haveI : IsZariskiLocalAtTarget @Smooth := @HasRingHomProperty.instIsZariskiLocalAtTarget _ _ inferInstance
  haveI := isClosedUnderIsomorphisms_isIntegral.{0}
  have hsm : Smooth D.glue.toBase := prop_toBase D.glue (P := @Smooth) D.smooth
  have hpr : IsProper D.glue.toBase := prop_toBase D.glue (P := @IsProper) D.proper
  have hgi : GeometricallyIntegral D.glue.toBase :=
    (geometricallyIntegral_iff _).2 (prop_toBase D.glue (P := geometrically IsIntegral)
      fun U ↦ (geometricallyIntegral_iff _).1 (D.geometricallyIntegral U))
  exact ⟨⟨Over.mk D.glue.toBase, hsm, hpr, G, hG, hgi⟩, ⟨Iso.refl _⟩⟩

end HodgeLean.Foundations.Library.Families
