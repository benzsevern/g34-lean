module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalStalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

@[expose] public section

/-! # Ambient stalk coordinates from a frame on an open subsite -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
variable {M : SheafOfModules.{u} R} {U : Opens T}

/-- A frame on the open subsite gives a coordinate on every subordinate open. -/
def localSheafFrameCoordinate (e : M.over U ≅ SheafOfModules.unit (R.over U))
    (V : Opens T) (hV : V ≤ U) :
    M.val.obj (op V) ≃ₗ[R.obj.obj (op V)] (PresheafOfModules.unit R.obj).obj (op V) :=
  ((PresheafOfModules.evaluation (R.over U).obj (op (Over.mk (homOfLE hV)))).mapIso
    ((SheafOfModules.forget _).mapIso e)).toLinearEquiv

/-- The local coordinate uses the actual sheaf restriction on each subordinate open. -/
theorem localSheafFrameCoordinate_restrict
    (e : M.over U ≅ SheafOfModules.unit (R.over U))
    (V W : Opens T) (hV : V ≤ U) (hW : W ≤ U) (hWV : W ≤ V)
    (m : M.val.obj (op V)) :
    localSheafFrameCoordinate e W hW (M.val.presheaf.map (homOfLE hWV).op m) =
      (PresheafOfModules.unit R.obj).presheaf.map (homOfLE hWV).op
        (localSheafFrameCoordinate e V hV m) := by
  let f : Over.mk (homOfLE hW) ⟶ Over.mk (homOfLE hV) := Over.homMk (homOfLE hWV)
  exact PresheafOfModules.naturality_apply e.hom.val f.op m

/-- A local frame gives rank one over the actual ambient stalk ring. -/
def localSheafFrameStalkLinearEquiv {x : T} (hx : x ∈ U)
    (e : M.over U ≅ SheafOfModules.unit (R.over U)) :
    (sheafModuleStalkFunctor R x).obj M ≃ₗ[
      TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x]
        TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x :=
  localModuleStalkLinearEquiv hx (localSheafFrameCoordinate e)
    (localSheafFrameCoordinate_restrict e) ≪≫ₗ unitModuleStalkLinearEquiv R.obj x

/-- A frame on a neighbourhood gives finite generation of the ambient module stalk. -/
theorem localSheafFrameStalk_finite {x : T} (hx : x ∈ U)
    (e : M.over U ≅ SheafOfModules.unit (R.over U)) :
    Module.Finite (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x)
      ((sheafModuleStalkFunctor R x).obj M) :=
  Module.Finite.equiv (localSheafFrameStalkLinearEquiv hx e).symm

#print axioms localSheafFrameStalkLinearEquiv
#print axioms localSheafFrameStalk_finite
#print axioms localSheafFrameCoordinate
#print axioms localSheafFrameCoordinate_restrict
end HodgeLean.Foundations.LefschetzOneOne
