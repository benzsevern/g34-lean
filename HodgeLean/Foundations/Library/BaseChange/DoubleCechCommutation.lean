module

public import HodgeLean.Foundations.Library.BaseChange.DoubleCechRows

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (M : X.Modules) (K L : X.OrderedAffineCover)

/-- Horizontal and vertical restriction differentials commute before the
usual sign is inserted in the total differential.
Source: Hartshorne, Algebraic Geometry, III.4.5, double Čech comparison. -/
theorem doubleCech_horizontal_vertical (a b : ℕ) :
    (doubleCechVertical f M K L (a + 1) b).comp
      (doubleCechHorizontal f M K L a b) =
    (doubleCechHorizontal f M K L a (b + 1)).comp
      (doubleCechVertical f M K L a b) := by
  apply LinearMap.ext
  intro c
  funext s t
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, doubleCechVertical, doubleCechHorizontal,
    LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, OModulePresheaf.dOn_apply, map_sum, map_zsmul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_comm]
  apply congrArg (fun x => ((-1 : ℤ) ^ (j : ℕ)) •
    (((-1 : ℤ) ^ (k : ℕ)) • x))
  rw [OModulePresheaf.res_res, OModulePresheaf.res_res]

/-- The original restriction augmentation is compatible with the horizontal
differential, as an equality of actual section maps.
Source: Hartshorne, Algebraic Geometry, III.4.5. -/
theorem doubleCech_augment_horizontal (a : ℕ) :
    (doubleCechHorizontal f M K L a 0).comp (doubleCechAugment f M K L a) =
    (doubleCechAugment f M K L (a + 1)).comp ((toOModulePresheaf f M).d K a) := by
  apply LinearMap.ext
  intro c
  funext s t
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, doubleCechHorizontal, doubleCechAugment,
    LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, OModulePresheaf.d_apply, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun x => ((-1 : ℤ) ^ (j : ℕ)) • x)
  rw [OModulePresheaf.res_res, OModulePresheaf.res_res]

#print axioms doubleCech_horizontal_vertical
#print axioms doubleCech_augment_horizontal
end AlgebraicGeometry.Scheme.Modules
