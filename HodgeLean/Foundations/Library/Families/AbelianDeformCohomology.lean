module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyProofs

/-! Structure sheaf cohomology of an abelian variety in the affine Čech model.
The consequence of the cup and coproduct coordinates is the doubling formula
used by the scheme obstruction and the alternating inclusion used by the line
obstruction. -/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

open CategoryTheory.CartesianMonoidalCategory (fst snd)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

/-- External cup product gives the graded Künneth isomorphism on the
self-product of a separated scheme over a field.
The charts of the product cover can refine the projection pullbacks independently.
Source: The Stacks Project (2026), Lemma 33.29.1, Tag 0BED
(checked against source). -/
theorem abelian_Cech_kunneth
    (A : Over B) [IsSeparated A.hom]
    (K : A.left.OrderedAffineCover)
    (P : (A ⊗ A).left.OrderedAffineCover)
    (h₁ : ∀ i, ∃ j, P.U i ≤ (fst A A).left ⁻¹ᵁ K.U j)
    (h₂ : ∀ i, ∃ j, P.U i ≤ (snd A A).left ⁻¹ᵁ K.U j) :
    Nonempty (CechKunneth A K P) :=
  abelian_Cech_kunneth_aux A K P h₁ h₂

/-- Cup identifies degree two with the exterior square of degree one.
The reduced addition pullback on a pure wedge is its alternating tensor.
On a common refinement for doubling and the identity, doubling pulls
back the degree-two class as four times the refinement of that class.
Source: Conrad, *Abelian Varieties* (2015), §5.1, Proposition 5.1.1 and
Theorem 5.1.2 (checked against source). -/
theorem abelian_H2_eq_exteriorSquare_H1
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (K : A.left.OrderedAffineCover)
    (P : (A ⊗ A).left.OrderedAffineCover)
    (L : A.left.OrderedAffineCover)
    (D : CechKunneth A K P)
    (m : CechPullback μ[A] K P)
    (d : CechPullback (double A) K L)
    (r : CechPullback (𝟙 A) K L) :
    ∃ e : (⋀[k]^2 H[A; K; 1]) ≃ₗ[k] H[A; K; 2],
      (∀ x y : H[A; K; 1],
        e (exteriorPower.ιMulti k 2 ![x, y]) = D.baseCup.cup 1 1 x y ∧
        m.onH 2 (e (exteriorPower.ιMulti k 2 ![x, y])) -
            D.first.onH 2 (e (exteriorPower.ιMulti k 2 ![x, y])) -
            D.second.onH 2 (e (exteriorPower.ιMulti k 2 ![x, y])) =
          D.equiv 2 (DirectSum.lof k _ _ ⟨(1, 1), rfl⟩
            (alternatingTensor (k := k) x y))) ∧
      (∀ z : H[A; K; 2], d.onH 2 z = (4 : k) • r.onH 2 z) :=
  abelian_H2_eq_exteriorSquare_H1_aux A K P L D m d r

#print axioms abelian_Cech_kunneth
#print axioms abelian_H2_eq_exteriorSquare_H1

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
