module

public import HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_of_openCover

@[expose] public section

/-! # Pulling back morphisms of modules, and gluing morphisms along open covers

Tools for `ModulesGlueLocallyDirected.exists_glue_of_descentDatum` (H-mod unit HM-A2P-pol, step P).
* `ph φ z g₁ g₂ h₁ h₂`: for `φ : f₁^* N₁ ⟶ f₂^* N₂` over `Y` and `z : Z ⟶ Y` with `z ≫ f₁ = g₁`, `z ≫ f₂ = g₂`,
  the induced morphism `g₁^* N₁ ⟶ g₂^* N₂` (Mathlib's `Pseudofunctor.LocallyDiscreteOpToCat.pullHom`, written with
  `Scheme.Modules.pullback`); `ph_comp`, `ph_id`, `ph_ph`, `ph_congr`, `ph_conj` are its calculus;
* `pullHom_eq_ph`: Mathlib's `pullHom` for the pseudofunctor of modules is `ph`;
* `exists_hom_of_openCover`, `hom_ext_of_openCover`, `ph_ext`: morphisms of modules glue, and are determined, along a
  jointly surjective family of open immersions (from the FLT port `toDescentData_map_bijective_of_openCover`).
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.ModulesHomGlue

open HodgeLean.Foundations.Library.Families.ModulesPullbackTriv

/-- The pseudofunctor of sheaves of modules on schemes, with values in `Cat`.
Source: Mathlib `AlgebraicGeometry.Scheme.Modules.pseudofunctor` composed with `Bicategory.Adj.forget₁` (checked
against Mathlib source). -/
abbrev Mdl : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  (Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁

/-- Pullback of a morphism `φ : f₁^* N₁ ⟶ f₂^* N₂` along `z`, retargeted along `z ≫ f₁ = g₁` and `z ≫ f₂ = g₂`.
Source: Mathlib `CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom` (checked against Mathlib source). -/
def ph {Y X₁ X₂ Z : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {N₁ : X₁.Modules} {N₂ : X₂.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj N₁ ⟶ (Scheme.Modules.pullback f₂).obj N₂)
    (z : Z ⟶ Y) (g₁ : Z ⟶ X₁) (g₂ : Z ⟶ X₂) (h₁ : z ≫ f₁ = g₁) (h₂ : z ≫ f₂ = g₂) :
    (Scheme.Modules.pullback g₁).obj N₁ ⟶ (Scheme.Modules.pullback g₂).obj N₂ :=
  (pc z f₁ g₁ h₁ N₁).inv ≫ (Scheme.Modules.pullback z).map φ ≫ (pc z f₂ g₂ h₂ N₂).hom

/-- `ph` is compatible with composition.
Source: Mathlib `CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom` (checked against Mathlib source). -/
theorem ph_comp {Y X₁ X₂ X₃ Z : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃} {N₁ : X₁.Modules}
    {N₂ : X₂.Modules} {N₃ : X₃.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj N₁ ⟶ (Scheme.Modules.pullback f₂).obj N₂)
    (φ' : (Scheme.Modules.pullback f₂).obj N₂ ⟶ (Scheme.Modules.pullback f₃).obj N₃)
    (z : Z ⟶ Y) (g₁ : Z ⟶ X₁) (g₂ : Z ⟶ X₂) (g₃ : Z ⟶ X₃) (h₁ : z ≫ f₁ = g₁) (h₂ : z ≫ f₂ = g₂)
    (h₃ : z ≫ f₃ = g₃) :
    ph φ z g₁ g₂ h₁ h₂ ≫ ph φ' z g₂ g₃ h₂ h₃ = ph (φ ≫ φ') z g₁ g₃ h₁ h₃ := by
  simp only [ph, Category.assoc, Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_comp]

/-- `ph` of an identity.
Source: Mathlib `CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom` (checked against Mathlib source). -/
theorem ph_id {Y X Z : Scheme.{u}} {f : Y ⟶ X} {N : X.Modules} (z : Z ⟶ Y) (g : Z ⟶ X) (h h' : z ≫ f = g) :
    ph (𝟙 ((Scheme.Modules.pullback f).obj N)) z g g h h' = 𝟙 _ := by
  simp only [ph, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- `ph` along equal maps.
Source: Mathlib `CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom` (checked against Mathlib source). -/
theorem ph_congr {Y X₁ X₂ Z : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {N₁ : X₁.Modules} {N₂ : X₂.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj N₁ ⟶ (Scheme.Modules.pullback f₂).obj N₂)
    {z z' : Z ⟶ Y} (hz : z = z') (g₁ : Z ⟶ X₁) (g₂ : Z ⟶ X₂) (h₁ : z ≫ f₁ = g₁) (h₂ : z ≫ f₂ = g₂)
    (h₁' : z' ≫ f₁ = g₁) (h₂' : z' ≫ f₂ = g₂) :
    ph φ z g₁ g₂ h₁ h₂ = ph φ z' g₁ g₂ h₁' h₂' := by
  subst hz
  rfl

/-- `ph` along a composite is the iterated `ph`.
Source: Mathlib `CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom` (checked against Mathlib
source); here from `ModulesPullbackTriv.pc_assoc`. -/
theorem ph_ph {Y X₁ X₂ Z Z' : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {N₁ : X₁.Modules} {N₂ : X₂.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj N₁ ⟶ (Scheme.Modules.pullback f₂).obj N₂)
    (z : Z ⟶ Y) (g₁ : Z ⟶ X₁) (g₂ : Z ⟶ X₂) (h₁ : z ≫ f₁ = g₁) (h₂ : z ≫ f₂ = g₂)
    (z' : Z' ⟶ Z) (g₁' : Z' ⟶ X₁) (g₂' : Z' ⟶ X₂) (h₁' : z' ≫ g₁ = g₁') (h₂' : z' ≫ g₂ = g₂')
    (hh₁ : (z' ≫ z) ≫ f₁ = g₁') (hh₂ : (z' ≫ z) ≫ f₂ = g₂') :
    ph (ph φ z g₁ g₂ h₁ h₂) z' g₁' g₂' h₁' h₂' = ph φ (z' ≫ z) g₁' g₂' hh₁ hh₂ := by
  have e₁ := pc_assoc z' z f₁ (z' ≫ z) g₁ g₁' rfl h₁ h₁' hh₁ N₁
  have e₂ := pc_assoc z' z f₂ (z' ≫ z) g₂ g₂' rfl h₂ h₂' hh₂ N₂
  have i₁ : (pc z' g₁ g₁' h₁' N₁).inv ≫ (Scheme.Modules.pullback z').map (pc z f₁ g₁ h₁ N₁).inv =
      (pc (z' ≫ z) f₁ g₁' hh₁ N₁).inv ≫ (pc z' z (z' ≫ z) rfl ((Scheme.Modules.pullback f₁).obj N₁)).inv := by
    have := congrArg Iso.inv (Iso.ext (α := (Scheme.Modules.pullback z').mapIso (pc z f₁ g₁ h₁ N₁) ≪≫
      pc z' g₁ g₁' h₁' N₁) (β := pc z' z (z' ≫ z) rfl _ ≪≫ pc (z' ≫ z) f₁ g₁' hh₁ N₁) e₁)
    simpa only [Iso.trans_inv, CategoryTheory.Functor.mapIso_inv] using this
  simp only [ph, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% i₁, e₂, pc_naturality_assoc z' z (z' ≫ z) rfl φ, Iso.inv_hom_id_assoc]

/-- `ph` of a morphism conjugated by `pc` isomorphisms.
Source: `ModulesPullbackTriv.pc_assoc` (above). -/
theorem ph_conj {Y X₁ X₂ V T : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {N₁ : X₁.Modules} {N₂ : X₂.Modules}
    (u : V ⟶ Y) (G₁ : V ⟶ X₁) (G₂ : V ⟶ X₂) (hG₁ : u ≫ f₁ = G₁) (hG₂ : u ≫ f₂ = G₂)
    (Ψ : (Scheme.Modules.pullback G₁).obj N₁ ⟶ (Scheme.Modules.pullback G₂).obj N₂)
    (t : T ⟶ V) (q : T ⟶ Y) (h : t ≫ u = q) (K₁ : T ⟶ X₁) (K₂ : T ⟶ X₂) (hK₁ : q ≫ f₁ = K₁)
    (hK₂ : q ≫ f₂ = K₂) (ht₁ : t ≫ G₁ = K₁) (ht₂ : t ≫ G₂ = K₂) :
    ph ((pc u f₁ G₁ hG₁ N₁).hom ≫ Ψ ≫ (pc u f₂ G₂ hG₂ N₂).inv) t q q h h =
      (pc q f₁ K₁ hK₁ N₁).hom ≫ ph Ψ t K₁ K₂ ht₁ ht₂ ≫ (pc q f₂ K₂ hK₂ N₂).inv := by
  have e₁ := pc_assoc t u f₁ q G₁ K₁ h hG₁ ht₁ hK₁ N₁
  have e₂ := pc_assoc t u f₂ q G₂ K₂ h hG₂ ht₂ hK₂ N₂
  have i₁ : (pc t u q h ((Scheme.Modules.pullback f₁).obj N₁)).inv ≫
      (Scheme.Modules.pullback t).map (pc u f₁ G₁ hG₁ N₁).hom =
        (pc q f₁ K₁ hK₁ N₁).hom ≫ (pc t G₁ K₁ ht₁ N₁).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← e₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have i₂ : (Scheme.Modules.pullback t).map (pc u f₂ G₂ hG₂ N₂).inv ≫
      (pc t u q h ((Scheme.Modules.pullback f₂).obj N₂)).hom =
        (pc t G₂ K₂ ht₂ N₂).hom ≫ (pc q f₂ K₂ hK₂ N₂).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← e₂, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [ph, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% i₁, i₂]

/-- `ph` of a pulled-back morphism along the composite map.
Source: `ModulesPullbackTriv.pc_naturality` (above). -/
theorem ph_map {Y X₁ X₂ V T : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {N₁ : X₁.Modules} {N₂ : X₂.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj N₁ ⟶ (Scheme.Modules.pullback f₂).obj N₂) (g : V ⟶ Y) (t : T ⟶ V)
    (q : T ⟶ Y) (h : t ≫ g = q) :
    ph ((Scheme.Modules.pullback g).map φ) t q q h h = (Scheme.Modules.pullback q).map φ := by
  simp only [ph]
  rw [pc_naturality, Iso.inv_hom_id_assoc]

/-- If the pullback of `φ` along `g` is `Ψ` up to `pc` isomorphisms, then `ph φ` along `t ≫ g` is `ph Ψ` along `t`.
Source: `ph_conj` and `ph_map` (above). -/
theorem ph_of_map_eq {Y X₁ X₂ V T : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {N₁ : X₁.Modules} {N₂ : X₂.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj N₁ ⟶ (Scheme.Modules.pullback f₂).obj N₂) (g : V ⟶ Y)
    (G₁ : V ⟶ X₁) (G₂ : V ⟶ X₂) (h₁ : g ≫ f₁ = G₁) (h₂ : g ≫ f₂ = G₂)
    (Ψ : (Scheme.Modules.pullback G₁).obj N₁ ⟶ (Scheme.Modules.pullback G₂).obj N₂)
    (hφ : (Scheme.Modules.pullback g).map φ = (pc g f₁ G₁ h₁ N₁).hom ≫ Ψ ≫ (pc g f₂ G₂ h₂ N₂).inv)
    (t : T ⟶ V) (K₁ : T ⟶ X₁) (K₂ : T ⟶ X₂) (k₁ : (t ≫ g) ≫ f₁ = K₁) (k₂ : (t ≫ g) ≫ f₂ = K₂)
    (kt₁ : t ≫ G₁ = K₁) (kt₂ : t ≫ G₂ = K₂) :
    ph φ (t ≫ g) K₁ K₂ k₁ k₂ = ph Ψ t K₁ K₂ kt₁ kt₂ := by
  have e := ph_conj g G₁ G₂ h₁ h₂ Ψ t (t ≫ g) rfl K₁ K₂ k₁ k₂ kt₁ kt₂
  rw [← hφ, ph_map] at e
  rw [ph, e]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- `ph` along the composites themselves.
Source: `ModulesPullbackTriv.pc_rfl` (above). -/
theorem ph_rfl {Y X₁ X₂ Z : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {N₁ : X₁.Modules} {N₂ : X₂.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj N₁ ⟶ (Scheme.Modules.pullback f₂).obj N₂) (z : Z ⟶ Y) :
    ph φ z (z ≫ f₁) (z ≫ f₂) rfl rfl =
      (Scheme.Modules.pullbackComp z f₁).inv.app N₁ ≫ (Scheme.Modules.pullback z).map φ ≫
        (Scheme.Modules.pullbackComp z f₂).hom.app N₂ := by
  simp only [ph, pc_rfl, Iso.app_inv, Iso.app_hom]

/-- Mathlib's `pullHom` along the composites themselves, through `mapComp`.
Source: Mathlib `CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom` and
`Pseudofunctor.mapComp'_eq_mapComp` (checked against Mathlib source). -/
theorem mdl_pullHom_rfl {Y X₁ X₂ Z : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    {M₁ : Mdl.{u}.obj (.mk (Opposite.op X₁))} {M₂ : Mdl.{u}.obj (.mk (Opposite.op X₂))}
    (φ : (Mdl.{u}.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (Mdl.{u}.map f₂.op.toLoc).toFunctor.obj M₂) (z : Z ⟶ Y) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ z (z ≫ f₁) (z ≫ f₂) rfl rfl =
      (Mdl.{u}.mapComp f₁.op.toLoc z.op.toLoc).hom.toNatTrans.app M₁ ≫ (Mdl.{u}.map z.op.toLoc).toFunctor.map φ ≫
        (Mdl.{u}.mapComp f₂.op.toLoc z.op.toLoc).inv.toNatTrans.app M₂ := by
  have h₁ := congrArg (fun e ↦ e.hom.toNatTrans.app M₁)
    (Pseudofunctor.mapComp'_eq_mapComp (F := Mdl.{u}) f₁.op.toLoc z.op.toLoc)
  have h₂ := congrArg (fun e ↦ e.inv.toNatTrans.app M₂)
    (Pseudofunctor.mapComp'_eq_mapComp (F := Mdl.{u}) f₂.op.toLoc z.op.toLoc)
  exact congrArg₂ (· ≫ ·) h₁ (congrArg ((Mdl.{u}.map z.op.toLoc).toFunctor.map φ ≫ ·) h₂)

/-- Mathlib's `pullHom` for the pseudofunctor of modules is `ph`.
Source: Mathlib `AlgebraicGeometry.Scheme.Modules.pseudofunctor` (its `mapComp` is built from
`Scheme.Modules.pullbackComp`; checked against Mathlib source), `mdl_pullHom_rfl` and `ph_rfl` (above). -/
theorem pullHom_eq_ph {Y X₁ X₂ Z : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {N₁ : X₁.Modules} {N₂ : X₂.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj N₁ ⟶ (Scheme.Modules.pullback f₂).obj N₂)
    (z : Z ⟶ Y) (g₁ : Z ⟶ X₁) (g₂ : Z ⟶ X₂) (h₁ : z ≫ f₁ = g₁) (h₂ : z ≫ f₂ = g₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl.{u}) (X₁ := X₁) (X₂ := X₂) (M₁ := N₁) (M₂ := N₂)
        (f₁ := f₁) (f₂ := f₂) φ z g₁ g₂ h₁ h₂ = ph φ z g₁ g₂ h₁ h₂ := by
  subst h₁ h₂
  exact (mdl_pullHom_rfl (M₁ := N₁) (M₂ := N₂) φ z).trans (ph_rfl φ z).symm

/-- **Morphisms of modules are determined on an open cover.**
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`Scheme.Modules.toDescentData_map_bijective_of_openCover` (injectivity; checked against source). -/
theorem hom_ext_of_openCover {Y : Scheme.{u}} {A : Type v} {V : A → Scheme.{u}} (g : ∀ a, V a ⟶ Y)
    [∀ a, IsOpenImmersion (g a)] (hg : ∀ y : Y, ∃ a, y ∈ Set.range (g a).base) {L₁ L₂ : Y.Modules}
    {φ φ' : L₁ ⟶ L₂}
    (h : ∀ a, (Scheme.Modules.pullback (g a)).map φ = (Scheme.Modules.pullback (g a)).map φ') : φ = φ' :=
  (Scheme.Modules.toDescentData_map_bijective_of_openCover g hg L₁ L₂).1
    (Pseudofunctor.DescentData.hom_ext (fun a ↦ h a))

/-- Morphisms of pulled-back modules are determined by their `ph` along an open cover.
Source: `hom_ext_of_openCover` (above). -/
theorem ph_ext {Y X₁ X₂ : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {N₁ : X₁.Modules} {N₂ : X₂.Modules}
    {A : Type v} {V : A → Scheme.{u}} (g : ∀ a, V a ⟶ Y) [∀ a, IsOpenImmersion (g a)]
    (hg : ∀ y : Y, ∃ a, y ∈ Set.range (g a).base)
    {φ φ' : (Scheme.Modules.pullback f₁).obj N₁ ⟶ (Scheme.Modules.pullback f₂).obj N₂}
    (h : ∀ a, ∃ (G₁ : V a ⟶ X₁) (G₂ : V a ⟶ X₂) (h₁ : g a ≫ f₁ = G₁) (h₂ : g a ≫ f₂ = G₂),
      ph φ (g a) G₁ G₂ h₁ h₂ = ph φ' (g a) G₁ G₂ h₁ h₂) : φ = φ' := by
  refine hom_ext_of_openCover g hg (fun a ↦ ?_)
  obtain ⟨G₁, G₂, h₁, h₂, e⟩ := h a
  simp only [ph] at e
  rw [← cancel_epi (pc (g a) f₁ G₁ h₁ N₁).inv, ← cancel_mono (pc (g a) f₂ G₂ h₂ N₂).hom]
  simpa only [Category.assoc] using e

/-- The compatibility of local morphisms, in the form required by `Pseudofunctor.DescentData.Hom`.
Source: Mathlib `CategoryTheory.Pseudofunctor.DescentData.ofObj` and
`CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom` (checked against Mathlib source). -/
theorem comm_of_pullHom_eq {Y T : Scheme.{u}} {A : Type v} {V : A → Scheme.{u}} (g : ∀ a, V a ⟶ Y)
    (L₁ L₂ : Mdl.{u}.obj (.mk (Opposite.op Y)))
    (ψ : ∀ a, (Mdl.{u}.map (g a).op.toLoc).toFunctor.obj L₁ ⟶ (Mdl.{u}.map (g a).op.toLoc).toFunctor.obj L₂)
    (q : T ⟶ Y) (a b : A) (f₁ : T ⟶ V a) (f₂ : T ⟶ V b) (hf₁ : f₁ ≫ g a = q) (hf₂ : f₂ ≫ g b = q)
    (H₁ : (g a).op.toLoc ≫ f₁.op.toLoc = q.op.toLoc) (H₂ : (g b).op.toLoc ≫ f₂.op.toLoc = q.op.toLoc)
    (e : Pseudofunctor.LocallyDiscreteOpToCat.pullHom (ψ a) f₁ q q hf₁ hf₁ =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (ψ b) f₂ q q hf₂ hf₂) :
    (Mdl.{u}.map f₁.op.toLoc).toFunctor.map (ψ a) ≫
        ((Mdl.{u}.mapComp' (g a).op.toLoc f₁.op.toLoc q.op.toLoc H₁).inv.toNatTrans.app L₂ ≫
          (Mdl.{u}.mapComp' (g b).op.toLoc f₂.op.toLoc q.op.toLoc H₂).hom.toNatTrans.app L₂) =
      ((Mdl.{u}.mapComp' (g a).op.toLoc f₁.op.toLoc q.op.toLoc H₁).inv.toNatTrans.app L₁ ≫
          (Mdl.{u}.mapComp' (g b).op.toLoc f₂.op.toLoc q.op.toLoc H₂).hom.toNatTrans.app L₁) ≫
        (Mdl.{u}.map f₂.op.toLoc).toFunctor.map (ψ b) := by
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom] at e
  rw [← cancel_epi ((Mdl.{u}.mapComp' (g a).op.toLoc f₁.op.toLoc q.op.toLoc H₁).hom.toNatTrans.app L₁),
    reassoc_of% e]
  simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
  dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_obj]
  rw [Category.comp_id]

-- split attempt: the compatibility is its own lemma `comm_of_pullHom_eq` (above); measured: the kernel check of the
-- descent-data field types (`(toDescentData g).obj L` against the pseudofunctor's composites) times out at the
-- 200000 default and passes at 400000
set_option maxHeartbeats 400000 in
/-- Morphisms glue along an open cover, for the pseudofunctor of modules. Source: Hartshorne, *Algebraic Geometry*
(1977), Ch. II, Ex. 1.15 (morphisms of sheaves form a sheaf; citation not checked against the text); FLT port of
anthropics/fermats-last-theorem at 6e837e75, `Scheme.Modules.toDescentData_map_bijective_of_openCover`
(surjectivity; checked against source). -/
theorem exists_hom_of_openCover_mdl {Y : Scheme.{u}} {A : Type v} {V : A → Scheme.{u}} (g : ∀ a, V a ⟶ Y)
    [∀ a, IsOpenImmersion (g a)] (hg : ∀ y : Y, ∃ a, y ∈ Set.range (g a).base)
    (L₁ L₂ : Mdl.{u}.obj (.mk (Opposite.op Y)))
    (ψ : ∀ a, (Mdl.{u}.map (g a).op.toLoc).toFunctor.obj L₁ ⟶ (Mdl.{u}.map (g a).op.toLoc).toFunctor.obj L₂)
    (hψ : ∀ (a b : A) (T : Scheme.{u}) (q : T ⟶ Y) (t₁ : T ⟶ V a) (t₂ : T ⟶ V b) (h₁ : t₁ ≫ g a = q)
      (h₂ : t₂ ≫ g b = q), Pseudofunctor.LocallyDiscreteOpToCat.pullHom (ψ a) t₁ q q h₁ h₁ =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (ψ b) t₂ q q h₂ h₂) :
    ∃ φ : L₁ ⟶ L₂, ∀ a, (Mdl.{u}.map (g a).op.toLoc).toFunctor.map φ = ψ a := by
  let Φ : Pseudofunctor.DescentData.Hom ((Mdl.{u}.toDescentData g).obj L₁) ((Mdl.{u}.toDescentData g).obj L₂) :=
    { hom := ψ
      comm := fun T q a b f₁ f₂ hf₁ hf₂ ↦ comm_of_pullHom_eq g L₁ L₂ ψ q a b f₁ f₂ hf₁ hf₂
        (by rw [← hf₁]; rfl) (by rw [← hf₂]; rfl) (hψ a b T q f₁ f₂ hf₁ hf₂) }
  obtain ⟨φ, hφ⟩ := (Scheme.Modules.toDescentData_map_bijective_of_openCover g hg L₁ L₂).2 Φ
  exact ⟨φ, fun a ↦ congrArg (fun x ↦ Pseudofunctor.DescentData.Hom.hom x a) hφ⟩

/-- **Morphisms of modules glue along an open cover.** Local morphisms whose pullbacks agree on every scheme over
two pieces come from a global morphism.
Source: `exists_hom_of_openCover_mdl` and `pullHom_eq_ph` (above). -/
theorem exists_hom_of_openCover {Y : Scheme.{u}} {A : Type v} {V : A → Scheme.{u}} (g : ∀ a, V a ⟶ Y)
    [∀ a, IsOpenImmersion (g a)] (hg : ∀ y : Y, ∃ a, y ∈ Set.range (g a).base) (L₁ L₂ : Y.Modules)
    (ψ : ∀ a, (Scheme.Modules.pullback (g a)).obj L₁ ⟶ (Scheme.Modules.pullback (g a)).obj L₂)
    (hψ : ∀ (a b : A) (T : Scheme.{u}) (q : T ⟶ Y) (t₁ : T ⟶ V a) (t₂ : T ⟶ V b) (h₁ : t₁ ≫ g a = q)
      (h₂ : t₂ ≫ g b = q), ph (ψ a) t₁ q q h₁ h₁ = ph (ψ b) t₂ q q h₂ h₂) :
    ∃ φ : L₁ ⟶ L₂, ∀ a, (Scheme.Modules.pullback (g a)).map φ = ψ a := by
  obtain ⟨φ, hφ⟩ := exists_hom_of_openCover_mdl g hg L₁ L₂ ψ (fun a b T q t₁ t₂ h₁ h₂ ↦
    ((pullHom_eq_ph (ψ a) t₁ q q h₁ h₁).trans (hψ a b T q t₁ t₂ h₁ h₂)).trans
      (pullHom_eq_ph (ψ b) t₂ q q h₂ h₂).symm)
  exact ⟨φ, hφ⟩

end HodgeLean.Foundations.Library.Families.ModulesHomGlue
