module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLineMapReflection
public import HodgeLean.Foundations.LefschetzOneOne.GagaFramedRightInverse
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LocalModuleMonomorphisms

@[expose] public section

/-! # Invertibility of actual algebraic line arrows detected by analytification -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Analytification reflects invertibility of actual arrows between arbitrary algebraic lines. -/
theorem algebraic_line_map_isIso_of_analytic
    (M N : Line X.left) (f : M.module ⟶ N.module)
    [IsIso ((analytifyModules X).map f)] : IsIso f := by
  haveI : Epi f := schemeModule_epi_of_local_right_inverses f
    (algebraic_line_map_local_right_inverses_of_analytic X M N f)
  haveI : Mono f := by
    apply module_mono_of_local_restrictions f
    intro x
    obtain ⟨V, hx, s, hs, ⟨eM⟩, ⟨eN⟩⟩ :=
      algebraic_line_map_local_frame_splittings_of_analytic X M N f x
    haveI : Mono (f.over V) :=
      framed_module_mono_of_right_inverse (X.left.sheaf.over V) eM eN (f.over V) s hs
    haveI : Mono ((Scheme.Modules.overEquiv V).functor.map (f.over V)) := inferInstance
    haveI : Mono ((SheafOfModules.overFunctor X.left.ringCatSheaf V ⋙
        (Scheme.Modules.overEquiv V).functor).map f) :=
      inferInstanceAs (Mono ((Scheme.Modules.overEquiv V).functor.map (f.over V)))
    exact ⟨V, hx, mono_map_natIso (Scheme.Modules.overFunctorEquiv V) f⟩
  exact isIso_of_mono_of_epi f

/-- The detected algebraic inverse maps to the inverse of the specified actual analytic arrow. -/
theorem analytify_line_map_inverse (M N : Line X.left) (f : M.module ⟶ N.module)
    [IsIso ((analytifyModules X).map f)] :
    letI := algebraic_line_map_isIso_of_analytic X M N f
    (analytifyModules X).map (inv f) = inv ((analytifyModules X).map f) := by
  letI := algebraic_line_map_isIso_of_analytic X M N f
  exact (analytifyModules X).map_inv f

#print axioms analytify_line_map_inverse

#print axioms algebraic_line_map_isIso_of_analytic
end HodgeLean.Foundations.LefschetzOneOne
