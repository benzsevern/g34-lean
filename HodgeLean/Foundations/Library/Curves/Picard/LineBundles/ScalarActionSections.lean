module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarActions
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.FrameScalars

@[expose] public section

/-! # Section formulas for actual scalar actions

Tensor multiplication reads the scalar at one and preserves module morphisms.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual scalar action on sections multiplies by the coefficient at one. -/
theorem scalarActionIso_app {X : Scheme} (M : X.Modules) (a : unit X ≅ unit X)
    (U : X.Opens) (s : Γ(M, U)) :
    (scalarActionIso M a).hom.app U s =
      (show Γ(X, U) from a.hom.app U (1 : Γ(X, U))) • s := by
  change (tensorUnit M).hom.app U
      ((tensorMap a.hom (𝟙 M)).app U ((tensorUnit M).inv.app U s)) = _
  rw [tensorUnit_inv_section, tensorMap_section, tensorUnit_section]
  rfl

/-- Actual scalar actions commute with every module morphism. -/
theorem scalarActionIso_naturality {X : Scheme} {M N : X.Modules}
    (a : unit X ≅ unit X) (h : M ⟶ N) :
    (scalarActionIso M a).hom ≫ h = h ≫ (scalarActionIso N a).hom := by
  ext U s
  change h.app U ((scalarActionIso M a).hom.app U s) =
    (scalarActionIso N a).hom.app U (h.app U s)
  rw [scalarActionIso_app, scalarActionIso_app, Scheme.Modules.Hom.app_smul]

/-- The scalar action on the structure module is the specified automorphism. -/
theorem scalarActionIso_unit {X : Scheme} (a : unit X ≅ unit X) :
    scalarActionIso (unit X) a = a := by
  apply Iso.ext
  ext U s
  rw [scalarActionIso_app]
  change (show Γ(X, U) from a.hom.app U (1 : Γ(X, U))) *
    (show Γ(X, U) from s) = a.hom.app U s
  exact (mul_comm _ _).trans (unitEnd_app a.hom U s).symm

end HodgeLean.Foundations.Curves.Picard.LineBundles
