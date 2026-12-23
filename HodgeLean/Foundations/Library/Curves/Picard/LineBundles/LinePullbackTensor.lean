module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackTensorLocal
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LocalModuleIso

@[expose] public section

/-! # Actual line tensor products commute with arbitrary scheme pullback

The prescribed local frame calculation is detected on all stalks.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual tensor comparison under arbitrary pullback is invertible for line modules. -/
theorem pullbackTensorHom_isIso_line {X Y : Scheme} (f : X ⟶ Y) (L M : Line Y) :
    IsIso (pullbackTensorHom f L.module M.module) := by
  apply module_isIso_of_local_restrictions
  intro x
  obtain ⟨i, hi⟩ := L.frameCover.covers (f x)
  obtain ⟨j, hj⟩ := M.frameCover.covers (f x)
  let U := L.frameCover.opens i ⊓ M.frameCover.opens j
  refine ⟨f ⁻¹ᵁ U, ⟨hi, hj⟩, ?_⟩
  exact pullbackTensorHom_restrict_isIso f L M U
    (L.frameCover.frameOn i U inf_le_left) (M.frameCover.frameOn j U inf_le_right)

/-- The actual tensor product of line modules commutes with arbitrary scheme pullback. -/
def pullbackTensorIso {X Y : Scheme} (f : X ⟶ Y) (L M : Line Y) :
    (Scheme.Modules.pullback f).obj (tensor L.module M.module) ≅
      tensor ((Scheme.Modules.pullback f).obj L.module) ((Scheme.Modules.pullback f).obj M.module) :=
  letI := pullbackTensorHom_isIso_line f L M
  asIso (pullbackTensorHom f L.module M.module)

end HodgeLean.Foundations.Curves.Picard.LineBundles
