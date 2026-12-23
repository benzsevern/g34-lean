module

public import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
public import HodgeLean.Foundations.Library.BaseChange.FinitePushforwardSections

@[expose] public section

/-! # Coherent native modules under finite morphisms -/
noncomputable section
universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules

/-- Finite pushforward preserves finite type for quasicoherent modules,
using the original section actions on every affine open.
Source: Hartshorne, Algebraic Geometry, II.5.8(d). -/
theorem isFiniteType_finitePushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ((pushforward f).obj M).IsFiniteType := by
  have := isQuasicoherent_affinePushforward f M
  apply isFiniteType_of_finite_affine_sections
  exact finite_affine_sections_pushforward f M

/-- The affine-spectrum case is an instance of finite native pushforward.
Source: Hartshorne, Algebraic Geometry, II.5.8(d). -/
theorem isFiniteType_specPushforward_of_finite {R S : CommRingCat.{u}}
    (ε : R ⟶ S) (hε : ε.hom.Finite) (M : (Spec S).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    ((pushforward (Spec.map ε)).obj M).IsFiniteType := by
  have : IsFinite (Spec.map ε) := (IsFinite.SpecMap_iff ε).mpr hε
  exact isFiniteType_finitePushforward (Spec.map ε) M

#print axioms isFiniteType_finitePushforward
#print axioms isFiniteType_specPushforward_of_finite
end AlgebraicGeometry.Scheme.Modules
