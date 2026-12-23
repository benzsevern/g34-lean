module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalFrameStalk

@[expose] public section

/-! # Actual module stalk maps invertible on a neighbourhood -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
variable {M N : SheafOfModules.{u} R} {U : Opens T}

/-- A specified isomorphism on the open subsite gives coordinates on subordinate sections. -/
def localSheafIsoCoordinate (e : M.over U ≅ N.over U) (V : Opens T) (hV : V ≤ U) :
    M.val.obj (op V) ≃ₗ[R.obj.obj (op V)] N.val.obj (op V) :=
  ((PresheafOfModules.evaluation (R.over U).obj (op (Over.mk (homOfLE hV)))).mapIso
    ((SheafOfModules.forget _).mapIso e)).toLinearEquiv

/-- Those coordinates retain the actual section restrictions. -/
theorem localSheafIsoCoordinate_restrict (e : M.over U ≅ N.over U)
    (V W : Opens T) (hV : V ≤ U) (hW : W ≤ U) (hWV : W ≤ V)
    (m : M.val.obj (op V)) :
    localSheafIsoCoordinate e W hW (M.val.presheaf.map (homOfLE hWV).op m) =
      N.val.presheaf.map (homOfLE hWV).op (localSheafIsoCoordinate e V hV m) := by
  let f : Over.mk (homOfLE hW) ⟶ Over.mk (homOfLE hV) := Over.homMk (homOfLE hWV)
  exact PresheafOfModules.naturality_apply e.hom.val f.op m

/-- A local isomorphism gives a linear equivalence of the actual ambient module stalks. -/
def localSheafIsoStalkLinearEquiv {x : T} (hx : x ∈ U) (e : M.over U ≅ N.over U) :
    (sheafModuleStalkFunctor R x).obj M ≃ₗ[
      TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x]
      (sheafModuleStalkFunctor R x).obj N :=
  localModuleStalkLinearEquiv hx (localSheafIsoCoordinate e) (localSheafIsoCoordinate_restrict e)

/-- A module map invertible on a neighbourhood is invertible on the actual ambient stalk. -/
theorem sheafModuleStalkMap_isIso_of_over {x : T} (hx : x ∈ U) (f : M ⟶ N)
    [IsIso (f.over U)] : IsIso ((sheafModuleStalkFunctor R x).map f) := by
  let e := localSheafIsoStalkLinearEquiv hx (asIso (f.over U))
  have he : moduleStalkMap f.val x = e.toLinearMap := by
    apply LinearMap.ext
    intro m
    obtain ⟨V, hVU, hxV, m, rfl⟩ :=
      TopCat.Presheaf.exists_le_germ_eq (C := AddCommGrpCat.{u}) (X := T) M.val.presheaf m hx
    change moduleStalkMap f.val x (TopCat.Presheaf.germ M.val.presheaf V x hxV m) =
      localModuleStalkLinearMap hx (fun W hW ↦
        (localSheafIsoCoordinate (asIso (f.over U)) W hW).toLinearMap)
        (localSheafIsoCoordinate_restrict (asIso (f.over U)))
        (TopCat.Presheaf.germ M.val.presheaf V x hxV m)
    rw [moduleStalkMap_germ]
    exact (localModuleStalkLinearMap_germ (M := M.val) (N := N.val) hx
      (fun W hW ↦ (localSheafIsoCoordinate (asIso (f.over U)) W hW).toLinearMap)
      (localSheafIsoCoordinate_restrict (asIso (f.over U))) V hVU hxV m).symm
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (moduleStalkMap f.val x)
  rw [he]
  exact e.bijective

#print axioms sheafModuleStalkMap_isIso_of_over
#print axioms localSheafIsoCoordinate
#print axioms localSheafIsoCoordinate_restrict
#print axioms localSheafIsoStalkLinearEquiv
end HodgeLean.Foundations.LefschetzOneOne
