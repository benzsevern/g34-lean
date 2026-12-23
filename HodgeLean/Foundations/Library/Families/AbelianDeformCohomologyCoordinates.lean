module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinatesProofs

/-! Affine refinement and abelian degree-one and degree-two Čech coordinates. -/

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

/-- The map for a specified refinement of affine covers is bijective in positive degrees.
Source: The Stacks Project (2026), Lemma 30.2.6, Tag 01XD, and
Lemma 20.15.1, Tag 01FD (checked against source). -/
theorem structureCech_affineRefinement_bijective (X : Over B) [IsSeparated X.hom]
    {K L : X.left.OrderedAffineCover} (R : CechPullback (𝟙 X) K L) (n : ℕ) (hn : 0 < n) :
    Function.Bijective (R.onH n) :=
  structureCech_affineRefinement_bijective_aux X R n hn

/-- Two chart assignments for the same morphism induce the same Čech cohomology map.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD
(checked against source; Čech pullback and the refinement discussion). -/
theorem structureCech_pullback_chartIndependent {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) (n : ℕ) : F.onH n = G.onH n :=
  structureCech_pullback_chartIndependent_aux F G n

/-- Degree-one addition pullback has the two projection coordinates in the
ordered Künneth comparison.
Source: Conrad, *Abelian Varieties* (2015), §5.1, proof of Proposition 5.1.1
(checked against source). -/
theorem abelian_Cech_addition_degreeOne
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P) :
    ∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x :=
  abelian_Cech_addition_degreeOne_aux A D m

/-- With ordered Künneth coordinates and primitive degree-one pullback,
the product identifies the exterior square of degree one with degree two.
Source: Conrad, *Abelian Varieties* (2015), §5.1, paragraph after
Theorem 5.1.2 (checked against source). -/
theorem abelian_Cech_exteriorSquare_of_orderedKunneth
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (hm : ∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x) :
    ∃ e : (⋀[k]^2 H[A; K; 1]) ≃ₗ[k] H[A; K; 2],
      ∀ x y : H[A; K; 1], e (exteriorPower.ιMulti k 2 ![x, y]) = D.baseCup.cup 1 1 x y :=
  abelian_Cech_exteriorSquare_of_orderedKunneth_aux A D m hm

#print axioms structureCech_affineRefinement_bijective
#print axioms structureCech_pullback_chartIndependent
#print axioms abelian_Cech_addition_degreeOne
#print axioms abelian_Cech_exteriorSquare_of_orderedKunneth

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
