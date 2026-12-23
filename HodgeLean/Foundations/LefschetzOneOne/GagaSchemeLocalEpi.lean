module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LocalModuleMorphisms

@[expose] public section

/-! # Detecting scheme-module epimorphisms on actual open subsites -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
universe u

/-- Actual right inverses on a neighbourhood of every scheme point make a module arrow epic. -/
theorem schemeModule_epi_of_local_right_inverses {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (hs : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ s : N.over U ⟶ M.over U, s ≫ f.over U = 𝟙 (N.over U)) : Epi f := by
  constructor
  intro K g h hfg
  apply module_hom_ext_local g h
  intro x
  obtain ⟨U, hx, s, hs⟩ := hs x
  have he : g.over U = h.over U := by
    calc
      _ = s ≫ f.over U ≫ g.over U := by rw [← Category.assoc, hs, Category.id_comp]
      _ = s ≫ f.over U ≫ h.over U := by
        have hc := (SheafOfModules.overFunctor X.ringCatSheaf U).congr_map hfg
        simpa only [Functor.map_comp] using congrArg (fun a ↦ s ≫ a) hc
      _ = _ := by rw [← Category.assoc, hs, Category.id_comp]
  exact ⟨U, hx, eq_map_natIso (Scheme.Modules.overFunctorEquiv U) g h
    ((Scheme.Modules.overEquiv U).functor.congr_map he)⟩

#print axioms schemeModule_epi_of_local_right_inverses
end HodgeLean.Foundations.LefschetzOneOne
