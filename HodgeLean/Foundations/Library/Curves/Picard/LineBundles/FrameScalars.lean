module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Transport

@[expose] public section

/-! # Scalars of structure-module automorphisms

An actual structure-module automorphism determines compatible units on opens.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme}

/-- The linear map on structure sections of a module endomorphism. -/
abbrev unitEndLinear (f : unit X ⟶ unit X) (V : X.Opens) :
    Γ(X, V) →ₗ[Γ(X, V)] Γ(X, V) :=
  (f.val.app (Opposite.op V)).hom

/-- A structure-module endomorphism acts by multiplication by its value at one. -/
theorem unitEnd_app (f : unit X ⟶ unit X) (V : X.Opens) (r : Γ(X, V)) :
    unitEndLinear f V r = r * unitEndLinear f V 1 := by
  have h := (unitEndLinear f V).map_smul r (1 : Γ(X, V))
  exact (by simpa using h)

/-- The scalar unit of an actual structure-module automorphism. -/
def frameScalar (e : unit X ≅ unit X) (V : X.Opens) : Γ(X, V)ˣ where
  val := unitEndLinear e.hom V 1
  inv := unitEndLinear e.inv V 1
  val_inv := by
    have h := congrArg (fun f : unit X ⟶ unit X => f.app V (1 : Γ(X, V))) e.hom_inv_id
    change unitEndLinear e.inv V (unitEndLinear e.hom V 1) = 1 at h
    rwa [unitEnd_app] at h
  inv_val := by
    have h := congrArg (fun f : unit X ⟶ unit X => f.app V (1 : Γ(X, V))) e.inv_hom_id
    change unitEndLinear e.hom V (unitEndLinear e.inv V 1) = 1 at h
    rwa [unitEnd_app] at h

/-- Scalars of automorphisms commute with restriction. -/
theorem frameScalar_restrict (e : unit X ≅ unit X) {V W : X.Opens} (h : W ≤ V) :
    Units.map (X.presheaf.map (homOfLE h).op).hom (frameScalar e V) =
      frameScalar e W := by
  apply Units.ext
  have hn := PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op (1 : Γ(X, V))
  change unitEndLinear e.hom W (X.presheaf.map (homOfLE h).op 1) =
    X.presheaf.map (homOfLE h).op (unitEndLinear e.hom V 1) at hn
  simpa only [frameScalar, Units.coe_map, MonoidHom.coe_coe, map_one] using hn.symm

/-- Scalars of composite coordinate changes multiply in coordinate order. -/
theorem frameScalar_trans (e f : unit X ≅ unit X) (V : X.Opens) :
    frameScalar (e ≪≫ f) V = frameScalar e V * frameScalar f V := by
  apply Units.ext
  change unitEndLinear f.hom V (unitEndLinear e.hom V 1) = unitEndLinear e.hom V 1 * unitEndLinear f.hom V 1
  exact unitEnd_app f.hom V _

/-- The identity frame has scalar one on every open. -/
theorem frameScalar_refl (V : X.Opens) : frameScalar (Iso.refl (unit X)) V = 1 := by
  apply Units.ext
  rfl

end HodgeLean.Foundations.Curves.Picard.LineBundles
