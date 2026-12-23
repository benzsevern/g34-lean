module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologySuppliersProofs

/-! Cup, external cup, and the degree-one and degree-two inputs for Unit 4. -/

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

open CategoryTheory.CartesianMonoidalCategory (fst snd)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

/-- The front and back face formula descends to a bilinear Čech cup product.
Source: The Stacks Project (2026), §20.25, Eq. (20.25.3.2), Tag 07MB
(checked against source). -/
theorem structureCech_cup_exists (X : Over B) (K : X.left.OrderedAffineCover) :
    Nonempty (CechCup X K) :=
  structureCech_cup_exists_aux X K

/-- The ordered external cup on the affine Čech complex is bijective in each degree.
Source: The Stacks Project (2026), Lemma 33.29.1, Tag 0BED (checked against source). -/
theorem structureCech_orderedExternalCup_bijective
    (A : Over B) [IsSeparated A.hom] (K : A.left.OrderedAffineCover)
    (P : (A ⊗ A).left.OrderedAffineCover) (first : CechPullback (fst A A) K P)
    (second : CechPullback (snd A A) K P) (productCup : CechCup (A ⊗ A) P) (n : ℕ) :
    Function.Bijective (structureCechOrderedExternalCup A K P first second productCup n) :=
  structureCech_orderedExternalCup_bijective_aux A K P first second productCup n

/-- Pullback preserves products of degree-one classes, and the degree-one cup
products are skew in the source and target Čech models.
Source: The Stacks Project (2026), §20.25, Eq. (20.25.3.2), Tag 07MB
(checked against source). -/
theorem structureCech_cup_degreeOne_laws {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F : CechPullback f K L) (C : CechCup X K) (E : CechCup Y L) :
    (∀ x y : H[X; K; 1], F.onH 2 (C.cup 1 1 x y) = E.cup 1 1 (F.onH 1 x) (F.onH 1 y)) ∧
    (∀ x y : H[X; K; 1], C.cup 1 1 x y = -C.cup 1 1 y x) ∧
    (∀ x y : H[Y; L; 1], E.cup 1 1 x y = -E.cup 1 1 y x) :=
  structureCech_cup_degreeOne_laws_aux F C E

/-- Degree-one classes pull back along addition as the sum of their projection
pullbacks. Doubling multiplies the identity refinement of a class by two.
Source: Conrad, *Abelian Varieties* (2015), §5.1, Proposition 5.1.1
(checked against source). -/
theorem abelian_Cech_degreeOne_pullbacks
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K L : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (d : CechPullback (double A) K L) (r : CechPullback (𝟙 A) K L) :
    (∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x) ∧
    (∀ x : H[A; K; 1], d.onH 1 x = (2 : k) • r.onH 1 x) :=
  abelian_Cech_degreeOne_pullbacks_aux A D m d r

/-- Cup in degree two identifies the exterior square of degree one with the
degree-two cohomology of the affine Čech complex of an abelian variety.
Source: Conrad, *Abelian Varieties* (2015), §5.1, paragraph after Theorem 5.1.2
(checked against source). -/
theorem abelian_Cech_degreeTwo_cup_equiv
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (K : A.left.OrderedAffineCover) (C : CechCup A K) :
    ∃ e : (⋀[k]^2 H[A; K; 1]) ≃ₗ[k] H[A; K; 2],
      ∀ x y : H[A; K; 1], e (exteriorPower.ιMulti k 2 ![x, y]) = C.cup 1 1 x y :=
  abelian_Cech_degreeTwo_cup_equiv_aux A K C

#print axioms structureCech_cup_exists
#print axioms structureCech_orderedExternalCup_bijective
#print axioms structureCech_cup_degreeOne_laws
#print axioms abelian_Cech_degreeOne_pullbacks
#print axioms abelian_Cech_degreeTwo_cup_equiv

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
