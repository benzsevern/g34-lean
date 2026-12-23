module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LocalModuleMorphisms

@[expose] public section

/-! # Actual module monomorphisms detected on open neighbourhoods

Restriction identifies stalk maps and their injectivity on sections.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
universe u
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Actual module maps that are monic near every point are monic globally. -/
theorem module_mono_of_local_restrictions {X : Scheme.{u}} {M N : X.Modules} (h : M ⟶ N)
    (hloc : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Mono ((Scheme.Modules.restrictFunctor U.ι).map h)) : Mono h := by
  have hs (x : X) : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((Scheme.Modules.toPresheaf X).map h)) := by
    obtain ⟨U, hx, hU⟩ := hloc x
    letI := hU
    let q : U.toScheme := ⟨x, hx⟩
    have hrest : Mono ((TopCat.Presheaf.stalkFunctor (X := TopCat.of U.toScheme)
        AddCommGrpCat q).map ((Scheme.Modules.toPresheaf U.toScheme).map
          ((Scheme.Modules.restrictFunctor U.ι).map h))) := by
      apply ConcreteCategory.mono_of_injective
      apply TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
      intro V
      have hi : Mono ((SheafOfModules.evaluation U.toScheme.ringCatSheaf (Opposite.op V)).map
          ((Scheme.Modules.restrictFunctor U.ι).map h)) := inferInstance
      exact (ModuleCat.mono_iff_injective _).mp hi
    exact @mono_map_natIso _ _ _ _ _ _ (Scheme.Modules.restrictStalkNatIso U.ι q)
      M N h hrest
  constructor
  intro P g k hgk
  ext U s
  have hinj : Function.Injective (h.app U) := by
    apply TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
      (F := (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X)))
      ((Scheme.Modules.toPresheaf X).map h) U
    intro x hx
    exact (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp (hs x)
  have he := congrArg (fun m => m.app U s) hgk
  exact hinj he

/-- Actual pullback along an open immersion preserves monomorphisms of module sheaves. -/
theorem pullback_open_mono {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (h : M ⟶ N) [Mono h] :
    Mono ((Scheme.Modules.pullback f).map h) := by
  letI := restrictFunctor_mono f h
  exact mono_map_natIso (Scheme.Modules.restrictFunctorIsoPullback f) h

end HodgeLean.Foundations.Curves.Picard.LineBundles
