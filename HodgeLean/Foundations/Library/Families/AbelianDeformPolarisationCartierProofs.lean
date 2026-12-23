module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import HodgeLean.Foundations.Library.Algebra.HopfCartier
public import HodgeLean.Foundations.Library.AlgebraicGeometry.FiniteGrpObjEtale
public import HodgeLean.Foundations.Library.AlgebraicGeometry.StabilizerGrpObj

/-! Proofs for Cartier's theorem on the finite represented translation stabilizer. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u v

theorem exists_grpObj_of_representsStabilizer_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative) (L : X.left.Modules)
    {S : Scheme.{u}} (i : S ⟶ X.left) (hi : IsClosedImmersion i)
    (hrep : RepresentsStabilizer G L i) :
    letI := G.grpObjOverMk
    ∃ _ : GrpObj (Over.mk (i ≫ X.hom)), IsCommMonObj (Over.mk (i ≫ X.hom)) ∧
      IsMonHom (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ Over.mk X.hom) := by
  haveI : Mono i := ((IsClosedImmersion.iff_isFinite_and_mono i).1 hi).2
  exact HodgeLean.Foundations.Library.AlgebraicGeometry.StabilizerGrpObj.exists_grpObj_of_isInStabilizer_iff
    X G hcomm L i hrep

theorem HopfAlgebra.isReduced_of_finite_of_charZero_aux
    {k : Type u} {H : Type v} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Module.Finite k H] :
    IsReduced H :=
  HodgeLean.Foundations.Library.Algebra.HopfCartier.isReduced_of_finite_of_charZero (k := k)

theorem etale_of_isFinite_of_grpObj_of_charZero_aux
    {k : Type u} [Field k] [CharZero k] (H : Over (Spec (CommRingCat.of k)))
    [GrpObj H] [IsCommMonObj H] [IsFinite H.hom] :
    Etale H.hom :=
  HodgeLean.Foundations.Library.AlgebraicGeometry.FiniteGrpObjEtale.etale_hom_of_isFinite_of_charZero
    H

#print axioms exists_grpObj_of_representsStabilizer_aux
#print axioms HopfAlgebra.isReduced_of_finite_of_charZero_aux
#print axioms etale_of_isFinite_of_grpObj_of_charZero_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
