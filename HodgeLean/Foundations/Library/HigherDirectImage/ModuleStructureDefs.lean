module
-- shake: keep-all

public import HodgeLean.Foundations.Library.HigherDirectImage.IsotypicHomDefs
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Sheaves of modules from ring actions on abelian sheaves (unit C8b of the Leray chain C, definitions)

Unit C8b reads the `K[G]`-module structure of `p_* K` in `lem:gm` (weil-qsqrt3 v1.5, TeX l. 465–472)
off the deck transformations of the pulled-back family of `G`-covers. This file holds the generic
pieces, with no reference to the G34 family:

* `endModuleSheaf R A ρ`: an abelian sheaf `A` on `Y` with a ring morphism `ρ : R →+* End A` gives a
  sheaf of `R`-modules on `Y` with the same sections (`Module.compHom` section by section), and
  `endModuleSheafIso` identifies its underlying abelian sheaf `Hom_R(R, –)` with `A`.
* `isotypicHomSelfIso R`: `Hom_R(R, –) ≅ forget₂ (ModuleCat R) AddCommGrpCat`, evaluation at `1`.
* `constantPushforwardMap d M`: for a continuous self-map `d` of `X`, the canonical morphism from the
  constant sheaf `M_X` to `d_* M_X` (the adjoint of the restriction of the unit `M → Γ(X, M_X)` to
  `d⁻¹ X`; on locally constant sections, `s ↦ s ∘ d`), and `pushforwardConstEnd f d hd M` the
  endomorphism of `f_* M_X` it induces when `d ≫ f = f`.
* `pushforwardConstScalar f K`: the action of a ring `K` on `f_* K_X` through the constant sheaf.

The group and module laws of these maps are stated in `ModuleStructure`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.HigherDirectImage

/-- An additive functor induces a ring morphism on endomorphism rings (`Functor.mapEnd` with its
additivity).
Source: Mathlib `CategoryTheory.Functor.mapEnd` and `Functor.Additive`. -/
def mapEndRingHom {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (X : C) : End X →+* End (F.obj X) where
  toFun e := .of (F.map e.asHom)
  map_one' := End.ext (F.map_id X)
  map_mul' e e' := End.ext (F.map_comp e'.asHom e.asHom)
  map_zero' := End.ext (F.map_zero X X)
  map_add' e e' := End.ext
    (show F.map (e.asHom + e'.asHom) = F.map e.asHom + F.map e'.asHom from F.map_add)

/-- Evaluation of sheaf endomorphisms on the sections over `U`, as a ring morphism to the
additive endomorphisms of the group of sections.
Source: Mathlib `AddCommGrpCat.hom_comp`, `AddCommGrpCat.hom_id` (composition and identities of
abelian-group morphisms are those of additive maps). -/
def sectionAddEndRingHom {Y : TopCat.{0}} (A : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (U : (Opens Y)ᵒᵖ) : End A →+* AddMonoid.End (A.obj.obj U) where
  toFun e := (e.asHom.hom.app U).hom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `R`-module structure on the sections of `A` over `U`, `R` acting through
`ρ : R →+* End A`.
Source: Mathlib `Module.compHom`, `AddMonoid.End.applyModule`. -/
abbrev sectionModule {Y : TopCat.{0}} (R : Type) [Ring R] (A : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (ρ : R →+* End A) (U : (Opens Y)ᵒᵖ) : Module R (A.obj.obj U) :=
  Module.compHom (A.obj.obj U) ((sectionAddEndRingHom A U).comp ρ)

/-- The restriction maps of `A` are `R`-linear for `sectionModule`: the endomorphisms `ρ r` are
natural transformations.
Source: `CategoryTheory.NatTrans.naturality`. -/
def sectionLinearMap {Y : TopCat.{0}} (R : Type) [Ring R] (A : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (ρ : R →+* End A) {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) :
    letI := sectionModule R A ρ U
    letI := sectionModule R A ρ V
    A.obj.obj U →ₗ[R] A.obj.obj V :=
  letI := sectionModule R A ρ U
  letI := sectionModule R A ρ V
  { toFun := A.obj.map i
    map_add' := map_add (A.obj.map i).hom
    map_smul' := fun r x =>
      (ConcreteCategory.congr_hom ((ρ r).asHom.hom.naturality i) x).symm }

/-- The presheaf of `R`-modules with the sections of `A`, `R` acting through `ρ : R →+* End A`.
Source: Mathlib `Module.compHom` (module structure from a ring morphism to the additive
endomorphisms); M. Kashiwara, P. Schapira, Sheaves on Manifolds, Grundlehren 292 (1990), §2.2,
Definition 2.2.1 (sheaves with values in a category; citation not checked against the text). -/
def endModulePresheaf {Y : TopCat.{0}} (R : Type) [Ring R] (A : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (ρ : R →+* End A) : (Opens Y)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj U := letI := sectionModule R A ρ U; ModuleCat.of R (A.obj.obj U)
  map {U V} i :=
    letI := sectionModule R A ρ U
    letI := sectionModule R A ρ V
    ModuleCat.ofHom (sectionLinearMap R A ρ i)
  map_id U := (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map_injective (A.obj.map_id U)
  map_comp i j := (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map_injective (A.obj.map_comp i j)

/-- The underlying abelian presheaf of `endModulePresheaf R A ρ` is the presheaf of `A`.
Source: `ModuleCat.forget₂_map_homMk` (the underlying additive map of `homMk φ` is `φ`). -/
def endModulePresheafForgetIso {Y : TopCat.{0}} (R : Type) [Ring R]
    (A : TopCat.Sheaf AddCommGrpCat.{0} Y) (ρ : R →+* End A) :
    endModulePresheaf R A ρ ⋙ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0} ≅ A.obj :=
  NatIso.ofComponents (fun U => Iso.refl (A.obj.obj U)) (fun i =>
    (Category.comp_id _).trans (Category.id_comp (A.obj.map i)).symm)

/-- `endModulePresheaf R A ρ` is a sheaf: its underlying abelian presheaf is the sheaf `A`, and
`forget₂ (ModuleCat R) AddCommGrpCat` preserves limits and reflects isomorphisms.
Source: Mathlib `CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp`,
`CategoryTheory.Presheaf.isSheaf_of_iso_iff`. -/
theorem endModulePresheaf_isSheaf {Y : TopCat.{0}} (R : Type) [Ring R]
    (A : TopCat.Sheaf AddCommGrpCat.{0} Y) (ρ : R →+* End A) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Y) (endModulePresheaf R A ρ) :=
  (Presheaf.isSheaf_iff_isSheaf_comp (Opens.grothendieckTopology Y) (endModulePresheaf R A ρ)
    (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).2
    ((Presheaf.isSheaf_of_iso_iff (endModulePresheafForgetIso R A ρ)).2 A.property)

/-- The sheaf of `R`-modules with the sections of `A`, `R` acting through `ρ : R →+* End A`.
Source: `endModulePresheaf`, `endModulePresheaf_isSheaf`; Kashiwara–Schapira (1990), §2.2,
Definition 2.2.1 (citation not checked against the text). -/
def endModuleSheaf {Y : TopCat.{0}} (R : Type) [Ring R] (A : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (ρ : R →+* End A) : TopCat.Sheaf (ModuleCat.{0} R) Y :=
  ⟨endModulePresheaf R A ρ, endModulePresheaf_isSheaf R A ρ⟩

/-- `Hom_R(R, M) ≃ M` as abelian groups, by evaluation at `1`.
Source: Mathlib `LinearMap.toSpanSingleton`, `LinearMap.ext_ring`. -/
def selfHomAddEquiv (R : Type) [Ring R] (M : ModuleCat.{0} R) :
    (ModuleCat.of R R ⟶ M) ≃+ M where
  toFun f := f.hom 1
  invFun m := ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)
  left_inv f := ModuleCat.hom_ext (LinearMap.ext_ring (one_smul R (f.hom 1)))
  right_inv m := one_smul R m
  map_add' _ _ := rfl

/-- The σ-multiplicity functor at the free module of rank one is the forgetful functor:
`Hom_R(R, –) ≅ forget₂ (ModuleCat R) AddCommGrpCat`, by evaluation at `1`.
Source: `selfHomAddEquiv`; Mathlib `preadditiveCoyoneda`. -/
def isotypicHomSelfIso (R : Type) [Ring R] :
    isotypicHom R R ≅ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0} :=
  NatIso.ofComponents (fun M => (selfHomAddEquiv R M).toAddCommGrpIso) (fun _ => rfl)

/-- On sheaves, `Hom_R(R, –)` applied section by section is the forgetful functor applied section
by section.
Source: `isotypicHomSelfIso`; Mathlib `fullyFaithfulSheafToPresheaf`. -/
def isotypicHomSheafSelfIso (R : Type) [Ring R] (Y : TopCat.{0})
    (S : TopCat.Sheaf (ModuleCat.{0} R) Y) :
    (isotypicHomSheaf R R Y).obj S ≅
      (sheafCompose (Opens.grothendieckTopology Y) (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj S :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).preimageIso
    (Functor.isoWhiskerLeft S.obj (isotypicHomSelfIso R))

/-- The underlying abelian sheaf `Hom_R(R, –)` of `endModuleSheaf R A ρ` is `A`.
Source: `isotypicHomSheafSelfIso`, `endModulePresheafForgetIso`. -/
def endModuleSheafIso {Y : TopCat.{0}} (R : Type) [Ring R] (A : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (ρ : R →+* End A) : (isotypicHomSheaf R R Y).obj (endModuleSheaf R A ρ) ≅ A :=
  isotypicHomSheafSelfIso R Y (endModuleSheaf R A ρ) ≪≫
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).preimageIso
      (endModulePresheafForgetIso R A ρ)

/-- The canonical morphism `M_X ⟶ d_* M_X` for a continuous self-map `d` of `X`: under the
adjunction `constantSheaf ⊣ Γ(X, –)` it is the unit `M → Γ(X, M_X)` followed by restriction to
`d⁻¹ X`. On locally constant sections it is `s ↦ s ∘ d`.
Source: Mathlib `CategoryTheory.constantSheafAdj`; M. Kashiwara, P. Schapira, Sheaves on
Manifolds, Grundlehren 292 (1990), §2.3, Proposition 2.3.3 (inverse image of a constant sheaf;
citation not checked against the text). -/
def constantPushforwardMap {X : TopCat.{0}} (d : X ⟶ X) (M : AddCommGrpCat.{0}) :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} d).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) :=
  ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{0}
      (isTerminalTop : IsTerminal (⊤ : Opens X))).homEquiv _ _).symm
    ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{0}
        (isTerminalTop : IsTerminal (⊤ : Opens X))).unit.app M ≫
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.map
        (homOfLE (le_top : (Opens.map d).obj ⊤ ≤ ⊤)).op)

/-- For `d ≫ f = f`, the endomorphism of `f_* M_X` induced by `constantPushforwardMap d M`: on
sections over `U`, `s ↦ s ∘ d` on `f⁻¹ U`.
Source: `constantPushforwardMap`; the same pattern as `s2v_pushforwardDeck`
(`SchoenTowerCochainAugmentation`) for singular cochains. -/
def pushforwardConstEnd {X Y : TopCat.{0}} (f : X ⟶ Y) (d : X ⟶ X) (hd : d ≫ f = f)
    (M : AddCommGrpCat.{0}) :
    End ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) :=
  .of ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map (constantPushforwardMap d M) ≫
    eqToHom (by
      change (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (d ≫ f)).obj _ = _
      rw [hd]))

/-- Pushforward of abelian sheaves is additive (named here, where instance search does not find
the ported instance).
Source: ported `Stacks.Topology.pushforwardSheafFunctor_additive`. -/
instance pushforward_addCommGrp_additive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).Additive where
  map_add := rfl

/-- The action of a ring `K` on `f_* K_X` through the constant sheaf: `c` acts by
`f_*(c · –)`.
Source: Mathlib `ModuleCat.smul`, `constantSheaf` (additive: `Mathlib.CategoryTheory.Sites.Abelian`),
`mapEndRingHom`. -/
def pushforwardConstScalar {X Y : TopCat.{0}} (f : X ⟶ Y) (K : Type) [Ring K] :
    K →+* End ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of K))) :=
  (mapEndRingHom (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f) _).comp
    ((mapEndRingHom (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
      (AddCommGrpCat.of K)).comp (ModuleCat.smul (ModuleCat.of K K)))

end HodgeLean.Foundations.Library.HigherDirectImage
