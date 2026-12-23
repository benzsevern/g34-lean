module

public import HodgeLean.Foundations.Library.BaseChange.DoubleCechAugmentation
public import HodgeLean.Foundations.Library.BaseChange.InitialColumnQuasiIso

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) [IsSeparated g]
    (M : Y.Modules) [M.IsQuasicoherent] (K L : Y.OrderedAffineCover)

/-- Gluing and affine acyclicity make the original augmentation a
quasi-isomorphism in each natural-degree column.
Source: Hartshorne, Algebraic Geometry, III.3.5 and III.4.5. -/
theorem doubleCechColumnAugmentationNat_quasiIso (a : ℕ) :
    QuasiIso (doubleCechColumnAugmentationNat g M K L a) := by
  apply HodgeLean.Foundations.Library.BaseChange.initialColumn_quasiIso
  · intro z hz
    exact doubleCech_row_initial g M K L a z hz
  · intro q z hz
    have hd (b : ℕ) :
        (doubleCechColumnNat g M K L a).d b (b + 1) =
          ModuleCat.ofHom (doubleCechVertical g M K L a b) :=
      CochainComplex.of_d (fun b => ModuleCat.of A (doubleCech g M K L a b))
        (fun b => ModuleCat.ofHom (doubleCechVertical g M K L a b)) b
    rw [show q + 2 = (q + 1) + 1 by omega, hd] at hz
    obtain ⟨x, hx⟩ := doubleCech_row_positive g M K L a q z hz
    exact ⟨x, by rw [hd]; exact hx⟩

#print axioms doubleCechColumnAugmentationNat_quasiIso
end AlgebraicGeometry.Scheme.Modules
