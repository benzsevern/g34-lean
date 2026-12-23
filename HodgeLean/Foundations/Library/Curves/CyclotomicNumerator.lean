module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.CyclotomicNumeratorProofs

/-!
# Period map and scaled square of the cyclotomic numerator

For any Galois cover `D` with group `G`, any subgroup `H` and any character `χ : H →* ℂˣ`,
the numerator `D.cyclotomicNumerator H χ` pulls back on rational `H¹` by the transpose of the
integral group-ring action of `cyclotomicCoefficient H χ` on the periods, and its square is
multiplication by `|H|` composed with itself. Claimed: these two facts, for every cover and
character. Not claimed: anything about the image.
-/

@[expose] public section

noncomputable section
open CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native
namespace GaloisCurveCover

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The cyclotomic numerator pulls back on rational `H¹` by the transpose of the integral
period action of `cyclotomicCoefficient H χ`, in the curve's own Jacobian marking.
Source: G34 v1.5, Proposition 4.6, Step 2 (`N_0 e′ ∈ ℤ[G]`), checked against source;
`curveJacobian_integralDeckSum_period` and `curveJacobian_algebraicDeck_pullback`. -/
theorem cyclotomicNumerator_period {G : Type} [Group G] [Fintype G]
    {r : ℕ} (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ)
    (x : HQ (curveJacobian D.C).X 1) (l : abelianPeriodLattice (curveJacobian D.C).X) :
    abelianPeriod (curveJacobian D.C).X (homPullback (D.cyclotomicNumerator H χ).hom 1 x) l =
      abelianPeriod (curveJacobian D.C).X x
        (curveJacobian_mark D.C (integralAction (curvePeriodAction D)
          (MarkedSupplierProjectors.cyclotomicCoefficient H χ)
          ((curveJacobian_mark D.C).symm l))) :=
  cyclotomicNumerator_period_aux D H χ x l

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The cyclotomic numerator is a projector scaled by `|H|`: `f ∘ f = [|H|] ∘ f`. Source: Serre,
Linear Representations of Finite Groups, §2.6, Theorem 8 (isotypic projectors), citation not checked
against the text; G34 v1.5, §4.1 and Proposition 4.6, Step 2, checked against source;
`MarkedSupplierProjectors.cyclotomicCoefficient_square` and `hom_square_of_lattice_square`. -/
theorem cyclotomicNumerator_sq {G : Type} [Group G] [Fintype G]
    {r : ℕ} (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ) :
    (D.cyclotomicNumerator H χ).hom ≫ (D.cyclotomicNumerator H χ).hom =
      (D.cyclotomicNumerator H χ).hom ^ (Nat.card H : ℤ) :=
  cyclotomicNumerator_sq_aux D H χ

-- Non-vacuity: at the trivial subgroup and character the coefficient is `1` at `1` and `0`
-- elsewhere, so the numerator is the deck sum of the identity alone and the scale is `1`.
example {G : Type} [Group G] [Fintype G] {r : ℕ} (D : GaloisCurveCover G r) :
    ((D.cyclotomicNumerator ⊥ 1).hom ≫ (D.cyclotomicNumerator ⊥ 1).hom =
      (D.cyclotomicNumerator ⊥ 1).hom ^ (1 : ℤ)) := by
  have h := GaloisCurveCover.cyclotomicNumerator_sq D ⊥ 1
  rwa [Subgroup.card_bot, Nat.cast_one] at h

-- The scale is the subgroup order, not `orderOf χ`: at the trivial character of `H = ⊤` the
-- coefficient is constant `1` and the deck sum squares to `|G|` times itself.
example {G : Type} [Group G] [Fintype G] {r : ℕ} (D : GaloisCurveCover G r) :
    (D.cyclotomicNumerator ⊤ 1).hom ≫ (D.cyclotomicNumerator ⊤ 1).hom =
      (D.cyclotomicNumerator ⊤ 1).hom ^ (Nat.card G : ℤ) := by
  have h := GaloisCurveCover.cyclotomicNumerator_sq D ⊤ 1
  rwa [Subgroup.card_top] at h

-- Falsification check: at `H = ⊤` and `χ = 1` every cyclotomic coefficient is `1`, so the
-- numerator is the full deck sum (the norm element), whose square is `|G|` times itself.
-- A scale of `orderOf χ = 1` in place of `Nat.card H` would be false for every nontrivial `G`.
example {G : Type} [Group G] (g : G) :
    MarkedSupplierProjectors.cyclotomicCoefficient (⊤ : Subgroup G) 1 g = 1 := by
  simp [MarkedSupplierProjectors.cyclotomicCoefficient]

example {G : Type} [Group G] [Fintype G] {r : ℕ} (D : GaloisCurveCover G r)
    (H : Subgroup G) (χ : H →* ℂˣ) (x : HQ (curveJacobian D.C).X 1)
    (l : abelianPeriodLattice (curveJacobian D.C).X) :
    abelianPeriod (curveJacobian D.C).X (homPullback (D.cyclotomicNumerator H χ).hom 1 x) l =
      abelianPeriod (curveJacobian D.C).X x
        (curveJacobian_mark D.C (integralAction (curvePeriodAction D)
          (MarkedSupplierProjectors.cyclotomicCoefficient H χ)
          ((curveJacobian_mark D.C).symm l))) :=
  GaloisCurveCover.cyclotomicNumerator_period D H χ x l

end GaloisCurveCover
end HodgeLean.Foundations.Program.G34Native
