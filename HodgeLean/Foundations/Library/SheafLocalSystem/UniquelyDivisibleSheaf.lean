module

public import HodgeLean.Foundations.Library.SheafLocalSystem.OfLocallyConstantDefs
public import Mathlib.GroupTheory.DivisibleHull
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Topology.Sheaves.Stalks

@[expose] public section

/-!
# The rational form of a uniquely divisible abelian sheaf (chain C, foundation of unit C11)

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.473 (the local system `R¹π̄_*(j_*L′)` has `K`-coefficients from the start;
the paper has no step that changes coefficients), citing DW1 arXiv:math/0310139v2 §2.
Paper silent (the coefficient change is an artefact of F1's abelian higher direct images); Mathlib
`DivisibleHull` (`Mathlib/GroupTheory/DivisibleHull.lean`: the divisible hull of an abelian group is a `ℚ`-module) and
Mathlib `Function.Injective.module`.

* Group level: on an abelian group `A` on which every `n ≠ 0` acts bijectively, the coercion `A → DivisibleHull A`
  is bijective (`coe_divisibleHull_bijective`), and `ratModule A h` is the `ℚ`-module structure transported from
  the divisible hull. It is data (a `def`, not an instance); its addition is the one of `A`. Every additive map
  between two such groups is then `ℚ`-linear (Mathlib `AddMonoidHom.toRatLinearMap`).
* Sheaf level: for an abelian sheaf `F` on a space `S` on which every `n • 𝟙 F` (`n ≠ 0`) is an isomorphism,
  `n •` is bijective on every group of sections (`nsmul_bijective_of_isIso`); `ratPresheaf F hdiv` has the sections of
  `F` with this `ℚ`-structure and the restrictions of `F` (`ℚ`-linear by `toRatLinearMap`); its composite with
  `forget₂` is `F` section by section (`ratPresheafCompForget₂Iso`, identity components), so it is a sheaf
  (`forget₂` preserves limits and reflects isomorphisms), `ratSheaf F hdiv`, with
  `ratSheafIso : forget₂ (ratSheaf F hdiv) ≅ F`.
* Stalks: `ParabolicLocalSystemProofs.stalk_forget₂_addEquiv` (moved here from `ParabolicFiberRestriction`, name
  and namespace kept) compares the stalk of a sheaf of `ℚ`-modules with the stalk of its underlying abelian sheaf, and
  `stalk_forget₂_addEquiv_germ` says it commutes with germs. Hence germ maps of `ratSheaf F hdiv` are bijective
  exactly where those of `F` are (`ratSheaf_germ_bijective_iff`), and `isLocallyConstantSheaf_ratSheaf`: if `F` has
  locally bijective germ maps and every stalk of `F` is a quotient of some `ℚⁿ`, then `ratSheaf F hdiv` is a locally
  constant sheaf of finite `ℚ`-modules (C2's `IsLocallyConstantSheaf`).
* Moved here as well, names and namespace kept (general, used by the checks): `ParabolicLocalSystemProofs.
  isIso_nsmul_forget₂` and `ParabolicLocalSystemProofs.isIso_nsmul_sheaf`.

General sheaf theory, no family or paper object.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace UniquelyDivisibleSheaf

section Group

variable (A : Type*) [AddCommGroup A]

/-- A group on which every `n ≠ 0` acts bijectively has unique division.
Source: Mathlib `HasUniqueDiv` (injectivity of `n • ·` for `n ≠ 0`). -/
theorem hasUniqueDiv_of_bijective (h : ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun a : A ↦ n • a)) :
    HasUniqueDiv A :=
  ⟨fun n hn ↦ (h n hn).1⟩

/-- For a group on which every `n ≠ 0` acts bijectively, the coercion `a ↦ a / 1` into the divisible hull is
bijective: injective by unique division, and `m / s` is the image of the unique `a` with `s • a = m`.
Source: Mathlib `DivisibleHull.coe_injective`, `DivisibleHull.mk_eq_mk_iff_smul_eq_smul`. -/
theorem coe_divisibleHull_bijective (h : ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun a : A ↦ n • a)) :
    Function.Bijective (DivisibleHull.coeAddMonoidHom A) := by
  have := hasUniqueDiv_of_bijective A h
  refine ⟨DivisibleHull.coe_injective, fun x ↦ ?_⟩
  induction x using DivisibleHull.ind with
  | mk m s =>
    obtain ⟨a, ha⟩ := (h s.val s.ne_zero).2 m
    refine ⟨a, ?_⟩
    change DivisibleHull.mk a 1 = DivisibleHull.mk m s
    rw [DivisibleHull.mk_eq_mk_iff_smul_eq_smul, PNat.one_coe, one_smul]
    exact ha

/-- The additive equivalence of a group on which every `n ≠ 0` acts bijectively with its divisible hull.
Source: Mathlib `AddEquiv.ofBijective`; `coe_divisibleHull_bijective`. -/
def divisibleHullEquiv (h : ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun a : A ↦ n • a)) :
    A ≃+ DivisibleHull A :=
  AddEquiv.ofBijective (DivisibleHull.coeAddMonoidHom A) (coe_divisibleHull_bijective A h)

/-- The `ℚ`-module structure of a uniquely divisible abelian group, as data: `c • a` is the preimage of
`c • (a / 1)` in the divisible hull. Its addition is the given one of `A`.
Source: Mathlib `DivisibleHull` (`Module ℚ (DivisibleHull M)`), `Function.Injective.module`. -/
@[instance_reducible]
def ratModule (h : ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun a : A ↦ n • a)) : Module ℚ A :=
  letI : SMul ℚ A := ⟨fun c a ↦ (divisibleHullEquiv A h).symm (c • divisibleHullEquiv A h a)⟩
  Function.Injective.module ℚ (divisibleHullEquiv A h).toAddMonoidHom (divisibleHullEquiv A h).injective
    fun _ _ ↦ (divisibleHullEquiv A h).apply_symm_apply _

end Group

section Sheaf

variable {S : Type} [TopologicalSpace S]

/-- If `n • 𝟙 F` is an isomorphism of an abelian sheaf, `n •` is bijective on every group of sections.
Source: Mathlib `NatIso.isIso_app_of_isIso`, `ConcreteCategory.bijective_of_isIso`. -/
theorem nsmul_bijective_of_isIso (F : Sheaf (Opens.grothendieckTopology (TopCat.of S)) AddCommGrpCat.{0})
    (U : (Opens (TopCat.of S))ᵒᵖ) (n : ℕ) (hn : IsIso (n • 𝟙 F)) :
    Function.Bijective (fun a : ToType (F.obj.obj U) ↦ n • a) := by
  have hι : (ObjectProperty.ι _).map (n • 𝟙 F) = n • 𝟙 F.obj := by
    rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]; rfl
  have hp : IsIso (n • 𝟙 F.obj) := by rw [← hι]; infer_instance
  have hU : IsIso (n • 𝟙 (F.obj.obj U)) := by
    have := NatIso.isIso_app_of_isIso (n • 𝟙 F.obj) U
    rwa [NatTrans.app_nsmul, NatTrans.id_app] at this
  exact ConcreteCategory.bijective_of_isIso (n • 𝟙 (F.obj.obj U))

variable (F : Sheaf (Opens.grothendieckTopology (TopCat.of S)) AddCommGrpCat.{0})
  (hdiv : ∀ n : ℕ, n ≠ 0 → IsIso (n • 𝟙 F))

/-- The `ℚ`-module structure on the sections of `F` over `U` (`ratModule`).
Source: `ratModule`, `nsmul_bijective_of_isIso`. -/
@[instance_reducible]
def sectionModule (U : (Opens (TopCat.of S))ᵒᵖ) : Module ℚ (ToType (F.obj.obj U)) :=
  ratModule (ToType (F.obj.obj U)) fun n hn ↦ nsmul_bijective_of_isIso F U n (hdiv n hn)

/-- The sections of `F` over `U` as a `ℚ`-module.
Source: `sectionModule`; Mathlib `ModuleCat.of`. -/
def sectionsModuleCat (U : (Opens (TopCat.of S))ᵒᵖ) : ModuleCat.{0} ℚ :=
  letI := sectionModule F hdiv U
  ModuleCat.of ℚ (ToType (F.obj.obj U))

/-- The restriction maps of `F`, which are `ℚ`-linear for the structures `sectionModule`.
Source: Mathlib `AddMonoidHom.toRatLinearMap`. -/
def restrictionHom {U V : (Opens (TopCat.of S))ᵒᵖ} (f : U ⟶ V) :
    sectionsModuleCat F hdiv U ⟶ sectionsModuleCat F hdiv V :=
  letI := sectionModule F hdiv U
  letI := sectionModule F hdiv V
  ModuleCat.ofHom (F.obj.map f).hom.toRatLinearMap

/-- The presheaf of `ℚ`-modules with the sections and restrictions of `F`.
Source: `sectionsModuleCat`, `restrictionHom`. -/
def ratPresheaf : (Opens (TopCat.of S))ᵒᵖ ⥤ ModuleCat.{0} ℚ where
  obj U := sectionsModuleCat F hdiv U
  map f := restrictionHom F hdiv f
  map_id U := by
    ext x
    exact ConcreteCategory.congr_hom (F.obj.map_id U) x
  map_comp f g := by
    ext x
    exact ConcreteCategory.congr_hom (F.obj.map_comp f g) x

/-- The underlying abelian presheaf of `ratPresheaf F hdiv` is `F`, with identity components.
Source: Mathlib `NatIso.ofComponents`. -/
def ratPresheafCompForget₂Iso :
    ratPresheaf F hdiv ⋙ forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0} ≅ F.obj :=
  NatIso.ofComponents (fun U ↦ Iso.refl (F.obj.obj U)) fun _ ↦ by ext; rfl

/-- `ratPresheaf F hdiv` is a sheaf: its composite with `forget₂` is isomorphic to `F`, and `forget₂` preserves
limits and reflects isomorphisms.
Source: Mathlib `CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp`, `CategoryTheory.Presheaf.isSheaf_of_iso_iff`. -/
theorem ratPresheaf_isSheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of S)) (ratPresheaf F hdiv) := by
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})]
  exact (Presheaf.isSheaf_of_iso_iff (ratPresheafCompForget₂Iso F hdiv)).2 F.property

/-- The sheaf of `ℚ`-modules whose underlying abelian sheaf is `F`.
Source: `ratPresheaf`, `ratPresheaf_isSheaf`. -/
def ratSheaf : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of S) :=
  ⟨ratPresheaf F hdiv, ratPresheaf_isSheaf F hdiv⟩

/-- The underlying abelian sheaf of `ratSheaf F hdiv` is `F`.
Source: Mathlib `fullyFaithfulSheafToPresheaf`; `ratPresheafCompForget₂Iso`. -/
def ratSheafIso :
    (sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj (ratSheaf F hdiv) ≅ F :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (ratPresheafCompForget₂Iso F hdiv)

end Sheaf

section Germs

variable {S : Type} [TopologicalSpace S]

/-- Isomorphic abelian presheaves have bijective germ maps at the same opens and points.
Source: Mathlib `TopCat.Presheaf.stalkFunctor_map_germ_apply`. -/
theorem germ_bijective_iff_of_iso {P Q : TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of S)} (e : P ≅ Q)
    (U : Opens S) (y : S) (hy : y ∈ U) :
    Function.Bijective (P.germ U y hy) ↔ Function.Bijective (Q.germ U y hy) := by
  let e₁ := (e.app (op U)).addCommGroupIsoToAddEquiv.toEquiv
  let e₂ := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).mapIso e).addCommGroupIsoToAddEquiv.toEquiv
  have h : ⇑(Q.germ U y hy) ∘ ⇑e₁ = ⇑e₂ ∘ ⇑(P.germ U y hy) :=
    funext fun s ↦ (TopCat.Presheaf.stalkFunctor_map_germ_apply U y hy e.hom s).symm
  calc Function.Bijective (P.germ U y hy)
      ↔ Function.Bijective (⇑e₂ ∘ ⇑(P.germ U y hy)) := (Equiv.comp_bijective _ e₂).symm
    _ ↔ Function.Bijective (⇑(Q.germ U y hy) ∘ ⇑e₁) := Iff.of_eq (congrArg Function.Bijective h.symm)
    _ ↔ Function.Bijective (Q.germ U y hy) := Equiv.bijective_comp e₁ _

end Germs

end UniquelyDivisibleSheaf

namespace ParabolicLocalSystemProofs

/-- The stalk of a sheaf of `ℚ`-modules, as an abelian group, is the stalk of its underlying abelian sheaf: the
forgetful functor `ModuleCat ℚ ⥤ AddCommGrpCat` preserves the filtered colimits defining stalks.
Source: Mathlib `CategoryTheory.Limits.isColimitOfPreserves`,
`ModuleCat.forget₂AddCommGroup_preservesFilteredColimits` (citation not checked against the text). -/
def stalk_forget₂_addEquiv {S : Type} [TopologicalSpace S]
    (G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of S)) (b : S) :
    ToType (G.presheaf.stalk b) ≃+
      ToType (TopCat.Presheaf.stalk
        ((sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj G).obj b) :=
  Iso.addCommGroupIsoToAddEquiv (X := (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).obj (G.presheaf.stalk b))
    (Y := TopCat.Presheaf.stalk ((sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj G).obj b)
    (IsColimit.coconePointUniqueUpToIso
      (isColimitOfPreserves (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}) (colimit.isColimit _))
      (colimit.isColimit _))

/-- Multiplication by `n ≠ 0` on the underlying abelian group of a `ℚ`-module is an isomorphism.
Source: Mathlib `ModuleCat` (a `ℚ`-linear category; `(n : ℚ)⁻¹` is an inverse). -/
theorem isIso_nsmul_forget₂ (M : ModuleCat.{0} ℚ) (n : ℕ) (hn : n ≠ 0) :
    IsIso (n • 𝟙 ((forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).obj M)) := by
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have e : n • 𝟙 ((forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).obj M) =
      (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).map ((n : ℚ) • 𝟙 M) := by
    rw [Nat.cast_smul_eq_nsmul ℚ n (𝟙 M), CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have hM : IsIso ((n : ℚ) • 𝟙 M) :=
    ⟨⟨(n : ℚ)⁻¹ • 𝟙 M, by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      mul_inv_cancel₀ hq, one_smul], by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      inv_mul_cancel₀ hq, one_smul]⟩⟩
  rw [e]
  infer_instance

/-- Multiplication by `n ≠ 0` is an isomorphism of an abelian sheaf whose section groups are all isomorphic to it
being so section by section.
Source: Mathlib `NatIso.isIso_of_isIso_app`, `CategoryTheory.isIso_of_reflects_iso`. -/
theorem isIso_nsmul_sheaf {S : Type} [TopologicalSpace S]
    (G : Sheaf (Opens.grothendieckTopology (TopCat.of S)) AddCommGrpCat.{0}) (n : ℕ)
    (h : ∀ U, IsIso (n • 𝟙 (G.obj.obj U))) : IsIso (n • 𝟙 G) := by
  have hp : IsIso (n • 𝟙 G.obj) := by
    have happ : ∀ U, IsIso ((n • 𝟙 G.obj).app U) := fun U ↦ by
      rw [NatTrans.app_nsmul, NatTrans.id_app]; exact h U
    exact NatIso.isIso_of_isIso_app _
  have hι : (ObjectProperty.ι _).map (n • 𝟙 G) = n • 𝟙 G.obj := by
    rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]; rfl
  have : IsIso ((ObjectProperty.ι _).map (n • 𝟙 G)) := by rw [hι]; exact hp
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

end ParabolicLocalSystemProofs

namespace UniquelyDivisibleSheaf

open ParabolicLocalSystemProofs

variable {S : Type} [TopologicalSpace S]

/-- The stalk comparison `stalk_forget₂_addEquiv` sends the germ of a section to its germ in the underlying abelian
sheaf.
Source: Mathlib `CategoryTheory.Limits.IsColimit.comp_coconePointUniqueUpToIso_hom`. -/
theorem stalk_forget₂_addEquiv_germ (G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of S)) (U : Opens S) (b : S)
    (hb : b ∈ U) (x : ToType (G.presheaf.obj (op U))) :
    stalk_forget₂_addEquiv G b (G.presheaf.germ U b hb x) =
      TopCat.Presheaf.germ ((sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj G).obj
        U b hb x := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfPreserves (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})
      (colimit.isColimit ((OpenNhds.inclusion b).op ⋙ G.presheaf)))
    (colimit.isColimit ((OpenNhds.inclusion b).op ⋙
      ((sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj G).obj))
    (op ⟨U, hb⟩)
  exact ConcreteCategory.congr_hom h x

/-- A sheaf of `ℚ`-modules and its underlying abelian sheaf have bijective germ maps at the same opens and
points.
Source: `stalk_forget₂_addEquiv_germ`; Mathlib `Equiv.comp_bijective`. -/
theorem germ_bijective_iff_forget₂ (G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of S)) (U : Opens S) (y : S)
    (hy : y ∈ U) :
    Function.Bijective (G.presheaf.germ U y hy) ↔
      Function.Bijective (TopCat.Presheaf.germ
        ((sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj G).obj U y hy) := by
  have h : ⇑(TopCat.Presheaf.germ ((sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj G).obj
      U y hy) = ⇑(stalk_forget₂_addEquiv G y).toEquiv ∘ ⇑(G.presheaf.germ U y hy) :=
    funext fun x ↦ (stalk_forget₂_addEquiv_germ G U y hy x).symm
  rw [h]
  exact (Equiv.comp_bijective _ (stalk_forget₂_addEquiv G y).toEquiv).symm

variable (F : Sheaf (Opens.grothendieckTopology (TopCat.of S)) AddCommGrpCat.{0})
  (hdiv : ∀ n : ℕ, n ≠ 0 → IsIso (n • 𝟙 F))

/-- The germ maps of `ratSheaf F hdiv` are bijective exactly where those of `F` are.
Source: `germ_bijective_iff_forget₂`, `germ_bijective_iff_of_iso`, `ratPresheafCompForget₂Iso`. -/
theorem ratSheaf_germ_bijective_iff (U : Opens S) (y : S) (hy : y ∈ U) :
    Function.Bijective ((ratSheaf F hdiv).presheaf.germ U y hy) ↔
      Function.Bijective (TopCat.Presheaf.germ F.obj U y hy) :=
  (germ_bijective_iff_forget₂ (ratSheaf F hdiv) U y hy).trans
    (germ_bijective_iff_of_iso (ratPresheafCompForget₂Iso F hdiv) U y hy)

/-- The stalks of `ratSheaf F hdiv` are, as abelian groups, the stalks of `F`.
Source: `stalk_forget₂_addEquiv`, `ratSheafIso`; Mathlib `TopCat.Presheaf.stalkFunctor`. -/
def ratSheafStalkAddEquiv (y : S) :
    ToType (TopCat.Presheaf.stalk F.obj y) ≃+ ToType ((ratSheaf F hdiv).presheaf.stalk y) :=
  let e₁ : ToType (TopCat.Presheaf.stalk F.obj y) ≃+ ToType (TopCat.Presheaf.stalk
      ((sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj (ratSheaf F hdiv)).obj y) :=
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of S) y).mapIso
      ((sheafToPresheaf _ _).mapIso (ratSheafIso F hdiv)).symm).addCommGroupIsoToAddEquiv
  e₁.trans (stalk_forget₂_addEquiv (ratSheaf F hdiv) y).symm

/-- If `F` has locally bijective germ maps and every stalk of `F` is a quotient of some `ℚⁿ`, then `ratSheaf F hdiv`
is a locally constant sheaf of finite `ℚ`-modules.
Source: `ratSheaf_germ_bijective_iff`, `ratSheafStalkAddEquiv`; Mathlib `AddMonoidHom.toRatLinearMap`,
`Module.Finite.of_surjective`. -/
theorem isLocallyConstantSheaf_ratSheaf
    (hloc : ∀ s : S, ∃ U : Opens S, s ∈ U ∧ ∀ (y : S) (hy : y ∈ U),
      Function.Bijective (TopCat.Presheaf.germ F.obj U y hy))
    (hfin : ∀ s : S, ∃ (n : ℕ) (f : (Fin n → ℚ) →+ ToType (TopCat.Presheaf.stalk F.obj s)),
      Function.Surjective f) :
    d1_LocalSystem.IsLocallyConstantSheaf (ratSheaf F hdiv) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨U, hxU, hU⟩ := hloc x
    exact ⟨U, hxU, fun y hy ↦ (ratSheaf_germ_bijective_iff F hdiv U y hy).2 (hU y hy)⟩
  · obtain ⟨n, f, hf⟩ := hfin x
    let g : (Fin n → ℚ) →+ ToType ((ratSheaf F hdiv).presheaf.stalk x) :=
      (ratSheafStalkAddEquiv F hdiv x).toAddMonoidHom.comp f
    exact Module.Finite.of_surjective g.toRatLinearMap ((ratSheafStalkAddEquiv F hdiv x).surjective.comp hf)

end UniquelyDivisibleSheaf

end HodgeLean.Foundations.Library.SheafLocalSystem
