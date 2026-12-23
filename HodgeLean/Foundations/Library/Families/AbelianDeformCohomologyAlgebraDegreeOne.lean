module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyAlgebraDegreeOneProofs

/-! # Degree-one dimension on the closed fibre

Three statements feed the degree-one bound `complex_abelianVariety_H1_O_finrank`.
The tangent space at the identity of a group law that is smooth of relative
dimension `g` over a field has dimension `g`. On an abelian variety in the
affine Čech model, contraction of the mixed `(1, n)` Künneth component of the
addition pullback with a functional is an odd derivation on cups with a
degree-one class. Linearly independent degree-one classes have a nonzero
iterated cup.

Not claimed here: the exterior algebra isomorphism in degrees above two, the
vanishing of Čech groups above the cover size (Unit 8.8), the cup algebra laws
(Unit 8.9), and the lower bound `finrank H¹ ≥ g`. -/

public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

open AbelianDeformCohomology (CechCup CechKunneth CechPullback structureCech)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

/-- The tangent space at the identity has the relative dimension.
Source: Hartshorne, *Algebraic Geometry* (1977), Ch. II, Proposition 8.7
(`m/m² ≅ Ω ⊗ k` at a rational point, citation not checked against the text). -/
theorem finrank_Lie_eq_of_smoothOfRelativeDimension
    (X : Over B) (G : RelativeGroupLaw k X.hom)
    (g : ℕ) [SmoothOfRelativeDimension g X.hom] :
    Module.finrank k (Lie X G) = g :=
  finrank_Lie_eq_of_smoothOfRelativeDimension_aux X G g

/-- Contraction is a derivation on cups with a degree-one class.
Source: Milne, *Abelian Varieties* (v2.00, 2008), Ch. I, §12, Eq. (3) and
Lemma 12.2 (checked against source). -/
theorem cupContraction_cup_degreeOne
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P) (φ : H[A; K; 1] →ₗ[k] k)
    (n : ℕ) (x : H[A; K; 1]) (y : H[A; K; n + 1]) :
    cupContraction D m φ (n + 1)
        ((show 1 + (n + 1) = n + 1 + 1 by omega) ▸ D.baseCup.cup 1 (n + 1) x y) =
      φ x • y - (show 1 + n = n + 1 by omega) ▸ D.baseCup.cup 1 n x (cupContraction D m φ n y) :=
  cupContraction_cup_degreeOne_aux A D m φ n x y

/-- Linearly independent degree-one classes have nonzero iterated cup.
Source: Milne, *Abelian Varieties* (v2.00, 2008), Ch. I, Lemma 12.2 (checked
against source). -/
theorem iteratedCup_ne_zero_of_linearIndependent
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (n : ℕ) (x : Fin (n + 1) → H[A; K; 1]) (hx : LinearIndependent k x) :
    iteratedCup D.baseCup n x ≠ 0 :=
  iteratedCup_ne_zero_of_linearIndependent_aux A D m n x hx

#print axioms finrank_Lie_eq_of_smoothOfRelativeDimension
#print axioms cupContraction_cup_degreeOne
#print axioms iteratedCup_ne_zero_of_linearIndependent

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
