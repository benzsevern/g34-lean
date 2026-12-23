module

public import HodgeConjecture.Mathlib.CategoryTheory.ZeroMorphismsCompat
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonFunctorial
public import Mathlib.CategoryTheory.Adjunction.Limits

public section

open CategoryTheory

namespace TopCat.Sheaf

universe u

/-- Lean v4.36 instance search does not index the general pullback instance against
the concrete `TopCat.ofHom` form. The general instance also requires an open embedding,
whereas the pullback adjunction gives preservation of zero for any continuous map. -/
instance pullbackOfHom_preservesZeroMorphisms
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (pullback AddCommGrpCat.{u} (TopCat.ofHom f)).PreservesZeroMorphisms :=
  @Functor.preservesZeroMorphisms_of_isLeftAdjoint _ _ _ _ _ _
    (pullback AddCommGrpCat.{u} (TopCat.ofHom f))
    (pullbackPushforwardAdjunction AddCommGrpCat.{u} (TopCat.ofHom f)).isLeftAdjoint

/-- Register finite-limit preservation at universe zero for the concrete
`TopCat.ofHom` form used by analytic hypercohomology. -/
instance pullbackOfHom_preservesFiniteLimits
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Limits.PreservesFiniteLimits (pullback AddCommGrpCat.{0} (TopCat.ofHom f)) :=
  HodgeLean.Topology.RationalSheafComparison.pullback_preservesFiniteLimits (TopCat.ofHom f)

/-- Register the additive pullback at universe zero for the concrete
`TopCat.ofHom` form used by analytic hypercohomology. -/
instance pullbackOfHom_additive
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (pullback AddCommGrpCat.{0} (TopCat.ofHom f)).Additive :=
  HodgeLean.Topology.RationalSheafComparison.pullback_additive (TopCat.ofHom f)

/-- Register finite-colimit preservation for concrete sheaf pullbacks via the
pullback–pushforward adjunction. -/
instance pullbackOfHom_preservesFiniteColimits
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Limits.PreservesFiniteColimits (pullback AddCommGrpCat.{0} (TopCat.ofHom f)) := by
  have : Limits.PreservesColimitsOfSize.{0, 0} (pullback AddCommGrpCat.{0} (TopCat.ofHom f)) :=
    (pullbackPushforwardAdjunction AddCommGrpCat.{0} (TopCat.ofHom f)).leftAdjoint_preservesColimits
  exact Limits.PreservesColimitsOfSize0.preservesFiniteColimits _

end TopCat.Sheaf
