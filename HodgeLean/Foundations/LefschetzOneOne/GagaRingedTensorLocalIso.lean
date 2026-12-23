module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensor
public import HodgeLean.Foundations.LefschetzOneOne.GagaSheafificationLocalIso

@[expose] public section

/-! # Actual tensor maps preserve neighbourhood isomorphisms -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite TopologicalSpace
open scoped MonoidalCategory
namespace HodgeLean.Foundations.LefschetzOneOne.RingedTensor
universe u
variable {T : TopCat.{u}} {R : TopCat.Sheaf CommRingCat.{u} T}
variable {M N P Q : SheafOfModules.{u} (scalarSheaf R)}

/-- Tensoring actual module maps invertible on the same open preserves that local invertibility. -/
theorem map_over_isIso (a : M ⟶ N) (b : P ⟶ Q) (U : Opens T)
    [IsIso (a.over U)] [IsIso (b.over U)] : IsIso ((map a b).over U) := by
  let h := PresheafOfModulesOfCommRing.Monoidal.tensorHom a.val b.val
  letI (W : (Over U)ᵒᵖ) : IsIso (((overAdditivePresheafFunctor (scalarSheaf R) U).map h).app W) := by
    let V := W.unop.left
    haveI : IsIso ((SheafOfModules.forget _).map (a.over U)) := by infer_instance
    haveI : IsIso ((SheafOfModules.forget _).map (b.over U)) := by infer_instance
    haveI : IsIso (a.val.app (op V)) :=
      inferInstanceAs (IsIso ((PresheafOfModules.evaluation ((scalarSheaf R).over U).obj W).map
        ((SheafOfModules.forget _).map (a.over U))))
    haveI : IsIso (b.val.app (op V)) :=
      inferInstanceAs (IsIso ((PresheafOfModules.evaluation ((scalarSheaf R).over U).obj W).map
        ((SheafOfModules.forget _).map (b.over U))))
    let aV : ModuleCat.of (R.obj.obj (op V)) (M.val.obj (op V)) ⟶
        ModuleCat.of (R.obj.obj (op V)) (N.val.obj (op V)) := a.val.app (op V)
    let bV : ModuleCat.of (R.obj.obj (op V)) (P.val.obj (op V)) ⟶
        ModuleCat.of (R.obj.obj (op V)) (Q.val.obj (op V)) := b.val.app (op V)
    haveI : IsIso aV := inferInstanceAs (IsIso (a.val.app (op V)))
    haveI : IsIso bV := inferInstanceAs (IsIso (b.val.app (op V)))
    haveI : IsIso (h.app (op V)) := inferInstanceAs (IsIso (aV ⊗ₘ bV))
    exact inferInstanceAs (IsIso ((forget₂ (ModuleCat (R.obj.obj (op V))) AddCommGrpCat).map
      (h.app (op V))))
  letI : IsIso ((overAdditivePresheafFunctor (scalarSheaf R) U).map h) :=
    NatIso.isIso_of_isIso_app _
  exact sheafification_over_isIso (scalarSheaf R) U h

#print axioms map_over_isIso
end HodgeLean.Foundations.LefschetzOneOne.RingedTensor
