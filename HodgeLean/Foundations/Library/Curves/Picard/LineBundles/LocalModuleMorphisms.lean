module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.RestrictionMono
public import Mathlib.Topology.Sheaves.Stalks

@[expose] public section

/-! # Local detection for actual module morphisms

The open restriction comparisons transport stalk maps and their cancellation laws.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
universe u
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- A natural isomorphism transports monicity of a mapped morphism. -/
theorem mono_map_natIso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (e : F ≅ G) {M N : C} (h : M ⟶ N) [Mono (F.map h)] : Mono (G.map h) := by
  constructor
  intro Z a b hab
  apply (cancel_mono (e.inv.app M)).mp
  apply (cancel_mono (F.map h)).mp
  simpa only [Category.assoc, e.inv.naturality h] using
    congrArg (fun k => k ≫ e.inv.app N) hab

/-- A natural isomorphism transports equality of mapped morphisms. -/
theorem eq_map_natIso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (e : F ≅ G) {M N : C} (h k : M ⟶ N) (hk : F.map h = F.map k) : G.map h = G.map k := by
  apply (cancel_epi (e.hom.app M)).mp
  rw [← e.hom.naturality h, ← e.hom.naturality k, hk]

/-- Actual module morphisms agreeing on all stalks agree globally. -/
theorem module_hom_ext_stalk {X : Scheme.{u}} {M N : X.Modules} (h k : M ⟶ N)
    (hs : ∀ x : X, (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((Scheme.Modules.toPresheaf X).map h) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((Scheme.Modules.toPresheaf X).map k)) : h = k := by
  ext U s
  apply TopCat.Presheaf.section_ext
    (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X)) U
    (h.app U s) (k.app U s)
  intro x hx
  have he := congrArg (fun m => m (M.presheaf.germ U x hx s)) (hs x)
  change N.presheaf.germ U x hx (h.app U s) = N.presheaf.germ U x hx (k.app U s)
  have hh := TopCat.Presheaf.stalkFunctor_map_germ_apply
    (F := M.presheaf) (G := N.presheaf) U x hx ((Scheme.Modules.toPresheaf X).map h) s
  have hk := TopCat.Presheaf.stalkFunctor_map_germ_apply
    (F := M.presheaf) (G := N.presheaf) U x hx ((Scheme.Modules.toPresheaf X).map k) s
  exact hh.symm.trans (he.trans hk)

/-- Actual module morphisms agreeing on a neighbourhood of every point agree globally. -/
theorem module_hom_ext_local {X : Scheme.{u}} {M N : X.Modules} (h k : M ⟶ N)
    (hloc : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      (Scheme.Modules.restrictFunctor U.ι).map h = (Scheme.Modules.restrictFunctor U.ι).map k) :
    h = k := by
  apply module_hom_ext_stalk (X := X) (M := M) (N := N) h k
  intro x
  obtain ⟨U, hx, hU⟩ := hloc x
  let q : U.toScheme := ⟨x, hx⟩
  have he := (Scheme.Modules.toPresheaf U.toScheme ⋙
    TopCat.Presheaf.stalkFunctor (X := TopCat.of U.toScheme) AddCommGrpCat q).congr_map hU
  exact eq_map_natIso (Scheme.Modules.restrictStalkNatIso U.ι q) h k he

end HodgeLean.Foundations.Curves.Picard.LineBundles
