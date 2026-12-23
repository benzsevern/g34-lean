module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationStalkComplexIso
public import HodgeLean.Foundations.Motives.CorrespondenceSheafComplexStalkQuasiIso

@[expose] public section

noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Sheafifying an actual presheaf complex map that is a quasi-isomorphism on every stalk
produces a quasi-isomorphism of sheaf complexes. -/
theorem additiveSheafificationComplexMap_quasiIso_of_stalk (Y : TopCat.{0})
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ} (f : K ⟶ L)
    (h : ∀ x : Y, QuasiIso
      (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso ((additiveSheafificationComplexFunctor Y).map f) := by
  apply additiveSheafComplex_quasiIso_of_stalk Y
  intro x
  let e := additiveSheafificationStalkComplexIso Y x
  exact (quasiIso_iff_of_arrow_mk_iso
    (((additivePresheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map f)
    (((additiveSheafStalkFunctor Y x).mapHomologicalComplex (.up ℕ)).map
      ((additiveSheafificationComplexFunctor Y).map f))
    (Arrow.isoMk (e.app K) (e.app L) (e.hom.naturality f).symm)).mp (h x)

end HodgeLean.Foundations.Motives
