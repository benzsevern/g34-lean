module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationCartierProofs

/-! # Cartier's theorem for the finite represented translation stabilizer

Three statements feed `finite_translation_stabilizer_etale`. A closed subscheme
representing the translation stabilizer of a line carries the commutative group
structure for which its inclusion is a homomorphism. A finite-dimensional
commutative Hopf algebra over a field of characteristic zero is reduced. A finite
commutative group object over the spectrum of a field of characteristic zero is
étale.

Scope: the field is arbitrary in the first statement and of characteristic zero in
the other two. Finiteness of the Hopf algebra and of the group object, and
commutativity of the group object, are hypotheses here; the versions without them
are not stated. Nothing is claimed in positive characteristic, where the group
algebra of `ℤ/2` over `ZMod 2` is a finite Hopf algebra that is not reduced.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u v

/-- A closed subscheme representing the translation stabilizer of a line carries a
commutative group structure over the base field for which the inclusion is a
homomorphism of group objects.
Source: G34 v1.5 §2.1 (moduli setting, checked against source); Edixhoven, van der Geer
and Moonen, *Abelian Varieties* (preliminary book version), Ch. 3, Proposition (3.6) and
Definition (3.7) (group structures and closed subgroup schemes through functors of
points, checked against source); FLT 6e837e75,
`RelativeGroupLaw.grpObjOverMk` and `RelativeGroupLaw.isInStabilizer_one`. -/
theorem exists_grpObj_of_representsStabilizer
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative) (L : X.left.Modules)
    {S : Scheme.{u}} (i : S ⟶ X.left) (hi : IsClosedImmersion i)
    (hrep : RepresentsStabilizer G L i) :
    letI := G.grpObjOverMk
    ∃ _ : GrpObj (Over.mk (i ≫ X.hom)), IsCommMonObj (Over.mk (i ≫ X.hom)) ∧
      IsMonHom (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ Over.mk X.hom) :=
  exists_grpObj_of_representsStabilizer_aux X G hcomm L i hi hrep

/-- A finite-dimensional commutative Hopf algebra over a field of characteristic zero
is reduced.
Source: Edixhoven, van der Geer and Moonen, *Abelian Varieties* (preliminary book version),
Ch. 3, Theorem (3.20) (Cartier, checked against source); Waterhouse, *Introduction to
Affine Group Schemes*, GTM 66 (1979), §11.4 (citation not checked against the text). -/
theorem HopfAlgebra.isReduced_of_finite_of_charZero
    {k : Type u} {H : Type v} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Module.Finite k H] :
    IsReduced H :=
  HopfAlgebra.isReduced_of_finite_of_charZero_aux (k := k)

/-- A finite commutative group object over the spectrum of a field of characteristic zero is étale
over it. Source: Edixhoven, van der Geer and Moonen, *Abelian Varieties* (preliminary book version),
Ch. 3, Theorem (3.20) (Cartier: reduced, hence smooth; checked against source); Waterhouse,
*Introduction to Affine Group Schemes*, GTM 66 (1979), §11.4 (citation not checked against the
text); FLT 6e837e75, `exists_hopfAlgebra_flat_of_grpObj_over_spec`; Mathlib
`Algebra.Etale.iff_exists_algEquiv_prod`. -/
theorem etale_of_isFinite_of_grpObj_of_charZero
    {k : Type u} [Field k] [CharZero k] (H : Over (Spec (CommRingCat.of k)))
    [GrpObj H] [IsCommMonObj H] [IsFinite H.hom] :
    Etale H.hom :=
  etale_of_isFinite_of_grpObj_of_charZero_aux H

#print axioms exists_grpObj_of_representsStabilizer
#print axioms HopfAlgebra.isReduced_of_finite_of_charZero
#print axioms etale_of_isFinite_of_grpObj_of_charZero

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
