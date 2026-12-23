module

public import HodgeConjecture.Mathlib.CategoryTheory.ZeroMorphismsCompat
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveEvaluation
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Sections of an injective additive sheaf form an injective abelian group. -/
theorem injectiveAdditiveSheaf_sections (Y : TopCat.{0})
    (F : TopCat.Sheaf AddCommGrpCat.{0} Y) [Injective F] (U : Opens Y) :
    Injective (F.obj.obj (op U)) := by
  have : Injective F.obj :=
    Injective.injective_of_adjoint
      (sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat) F
  exact injectiveAdditiveDiagram_evaluation _ F.obj (op U)

end HodgeLean.Foundations.Motives
