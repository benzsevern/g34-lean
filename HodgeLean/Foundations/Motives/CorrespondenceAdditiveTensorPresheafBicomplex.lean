module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorZero
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual sectionwise tensor bicomplex of two nonnegative additive presheaf complexes. -/
def additiveTensorPresheafBicomplex (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) :
    HomologicalComplex₂ (TopCat.Presheaf AddCommGrpCat.{0} Y) (.up ℕ) (.up ℕ) := by
  letI := additiveTensorPresheafBifunctor_additive (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_additive (Opens Y)
  exact (((additiveTensorPresheafBifunctor (Opens Y)).mapBifunctorHomologicalComplex
    (.up ℕ) (.up ℕ)).obj K).obj L

end HodgeLean.Foundations.Motives
