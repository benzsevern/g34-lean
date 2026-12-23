module

public import HodgeLean.Foundations.Library.Families.RelativeChernInputsProofs

/-! # Chern comparison and local period frames in an integral product marking

The Chern comparison identifies the class of evaluated frames on each marked slice.
The period-frame statement supplies continuous lattice coordinates near each base point.
Both use the integral product marking of a relative abelian scheme over a topological base.
-/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.CupProductOfNatural (sheafPullbackLinear)
open HodgeLean.Foundations.Library.ChernWhitney
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

/-- The first Chern class of a core evaluating the total line's frames on a marked slice
agrees with the marked pullback of the fibre line's rational Chern class.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 2.1.7
and Theorem 2.2.3 (checked against source for the fibrewise Chern class), and
`LineChernAnalytification` for the evaluated-frame comparison. -/
theorem markedSlice_lineFirstChern_eq_fibreChernClass
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [CompactSpace (ComplexPoint X)] [T2Space (ComplexPoint X)]
    (mark : IntegralProductMarking A q X hP) (b : B) :
    let a (y : ComplexPoint X) := relTorus_fibreIncl M A (q b) (mark.fibre b y)
    let c := L.frameCover.cocycle
    ∀ (core : VectorBundleCore ℂ (ComplexPoint X) (Fin 1 → ℂ) c.I),
      (∀ i, core.baseSet i = { y | (a y).underlying ∈ c.opens i }) →
      (∀ i j y, y ∈ core.baseSet i → y ∈ core.baseSet j →
        core.coordChange i j y =
          Point.evaluate (c.opens i ⊓ c.opens j)
            (c.value i j _ inf_le_left inf_le_right : Γ(A.total.left, c.opens i ⊓ c.opens j))
            (a y) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) →
      lineFirstChern (lineOfCore core) =
        cupComparison X 2 (sheafPullbackLinear
          (TopCat.ofHom ⟨mark.fibre b, (mark.fibre b).continuous⟩) 2
          (fibreChernClass A L (q b) (hP b))) :=
  markedSlice_lineFirstChern_eq_fibreChernClass_aux M A q L hP X mark b

/-- Near a base point, one complex frame size suffices for the fibres and the marked
periods have continuous coordinates in those frames.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1 and
Proposition 1.1.2 (checked against source for the fibrewise uniformization and period lattice),
and `exists_markedUniformization_periodCoordinates` for the marked loops. -/
theorem exists_continuous_markedPeriodFrames
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (mark : IntegralProductMarking A q X hP) (b₀ : B) :
    letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
    letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
      fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
    ∃ (U : TopologicalSpace.Opens B) (_ : b₀ ∈ U) (r : ℕ)
      (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ]
        (Fin (TopologicalSpace.dim (b1_complexFiber A (q b)).total.left) → ℂ)),
      ∀ w : abelianPeriodLattice X,
        Continuous (fun b : U ↦ (frame b).symm (mark.lattice b w).val) :=
  exists_continuous_markedPeriodFrames_aux M A q hP X mark b₀

#print axioms markedSlice_lineFirstChern_eq_fibreChernClass
#print axioms exists_continuous_markedPeriodFrames

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
