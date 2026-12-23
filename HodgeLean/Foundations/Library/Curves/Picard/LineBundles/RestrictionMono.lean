module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Transport
public import Mathlib.Algebra.Category.ModuleCat.Kernels

@[expose] public section

/-! # Actual module monomorphisms under open restriction

Injectivity of section maps is retained by the literal restriction functor.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Open restriction preserves monomorphisms of actual module sheaves. -/
theorem restrictFunctor_mono {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (h : M ⟶ N) [Mono h] :
    Mono ((Scheme.Modules.restrictFunctor f).map h) := by
  constructor
  intro P g k hk
  ext U s
  have hi : Mono ((SheafOfModules.evaluation Y.ringCatSheaf
      (Opposite.op (f ''ᵁ U))).map h) := inferInstance
  have hinj : Function.Injective (h.app (f ''ᵁ U)) :=
    (ModuleCat.mono_iff_injective _).mp hi
  have he := congrArg (fun m => m.app U s) hk
  change h.app (f ''ᵁ U) (g.app U s) = h.app (f ''ᵁ U) (k.app U s) at he
  exact hinj he

end HodgeLean.Foundations.Curves.Picard.LineBundles
