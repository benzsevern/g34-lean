module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationContinuityProofs

/-! # Relative continuity in an integral product marking

A topological product marking of a relative abelian scheme gives local constancy for the
marked fibre Chern class of a total-space line and local continuous real coordinates for
multiplication by `i` on a marked period. The statements apply over arbitrary topological bases.
-/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.CupProductOfNatural (sheafPullbackLinear)
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open scoped BigOperators CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

/-- The rational degree-two class of the actual fibre line is locally constant after pullback
to the reference fibre by the integral product marking.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 2.1.7
and Theorem 2.2.3 (checked against source for the fibrewise description). -/
theorem isLocallyConstant_markedFibreChernClass
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (mark : IntegralProductMarking A q X hP) :
    IsLocallyConstant (fun b ↦
      sheafPullbackLinear (TopCat.ofHom ⟨mark.fibre b, (mark.fibre b).continuous⟩) 2
        (fibreChernClass A L (q b) (hP b))) :=
  isLocallyConstant_markedFibreChernClass_aux M A q L hP X mark

/-- Near a base point, the imaginary multiple of a marked period is a real linear combination
of finitely many fixed reference periods in the marking, with continuous coefficients.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Proposition 1.1.2
(checked against source for the real period basis). -/
theorem exists_markedImaginaryPeriodCoefficients
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (mark : IntegralProductMarking A q X hP) (v : abelianPeriodLattice X) (b₀ : B) :
    letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
    letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
      fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
    let period (b : B) (w : abelianPeriodLattice X) := (mark.lattice b w).val
    ∃ (U : TopologicalSpace.Opens B), b₀ ∈ U ∧
      ∃ (n : ℕ) (p : Fin n → abelianPeriodLattice X) (a : Fin n → U → ℝ),
        (∀ j, Continuous (a j)) ∧
          ∀ b : U, Complex.I • period b v = ∑ j, (a j b : ℂ) • period b (p j) :=
  exists_markedImaginaryPeriodCoefficients_aux M A q hP X mark v b₀

#print axioms isLocallyConstant_markedFibreChernClass
#print axioms exists_markedImaginaryPeriodCoefficients

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
