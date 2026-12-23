module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Transport

@[expose] public section

/-! # Frames on all subordinate opens

Restriction to the over category reads a geometric frame directly on sections.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme}

/-- A geometric frame expressed on the over site of its open. -/
def frameOver {M : X.Modules} {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) :
    M.over U ≅ (unit X).over U :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app M ≪≫ e ≪≫
      (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv U).app (unit X)).symm)

/-- The coordinate equivalence of a geometric frame on a subordinate open. -/
def frameCoordinate {M : X.Modules} {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) (V : X.Opens) (h : V ≤ U) :
    Γ(M, V) ≃ₗ[Γ(X, V)] Γ(X, V) := by
  let F := frameOver e
  exact ((PresheafOfModules.evaluation (X.ringCatSheaf.over U).obj (Opposite.op (Over.mk (homOfLE h)))).mapIso
    ((SheafOfModules.forget _).mapIso F)).toLinearEquiv

/-- Frame coordinates commute with restriction inside their frame open. -/
theorem frameCoordinate_restrict {M : X.Modules} {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) {V W : X.Opens}
    (hV : V ≤ U) (hW : W ≤ U) (hWV : W ≤ V) (s : Γ(M, V)) :
    frameCoordinate e W hW (M.presheaf.map (homOfLE hWV).op s) =
      X.presheaf.map (homOfLE hWV).op (frameCoordinate e V hV s) := by
  let f : Over.mk (homOfLE hW) ⟶ Over.mk (homOfLE hV) := Over.homMk (homOfLE hWV)
  exact PresheafOfModules.naturality_apply (frameOver e).hom.val f.op s

end HodgeLean.Foundations.Curves.Picard.LineBundles
