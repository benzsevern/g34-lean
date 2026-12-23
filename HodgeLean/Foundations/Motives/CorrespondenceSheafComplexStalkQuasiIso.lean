module

public import HodgeLean.Foundations.Motives.CorrespondenceShortComplexStalkQuasiIso
public import Mathlib.Algebra.Homology.QuasiIso

@[expose] public section

noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Stalks jointly detect quasi-isomorphisms of actual additive sheaf complexes. -/
theorem additiveSheafComplex_quasiIso_of_stalk (Y : TopCat.{0})
    {I : Type*} {c : ComplexShape I}
    {K L : HomologicalComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) c} (f : K ⟶ L)
    (h : ∀ x : Y, QuasiIso (((additiveSheafStalkFunctor Y x).mapHomologicalComplex c).map f)) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff]
  apply additiveSheafShortComplex_quasiIso_of_stalk Y
  intro x
  haveI := h x
  have hi : QuasiIsoAt (((additiveSheafStalkFunctor Y x).mapHomologicalComplex c).map f) i :=
    inferInstance
  rw [quasiIsoAt_iff] at hi
  exact hi

end HodgeLean.Foundations.Motives
