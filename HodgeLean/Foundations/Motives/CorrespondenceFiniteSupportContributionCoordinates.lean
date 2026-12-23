module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportContributions

@[expose] public section

/-! # Exact point coordinates of individual finite-support contributions
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs Classical
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual contribution has its specified local value and zero at every
other point, before any ambient or neighbourhood transport.
Source: Hatcher, Algebraic Topology, §2.2, relative Mayer--Vietoris. -/
theorem finiteSupportLocalization_contribution (X : TopCat.{0}) [T1Space X]
    (A : Set X) (hA : A.Finite) (n : ℕ) (x : A)
    (α : RelativeHomology ℚ (pointComplementPair x.val) n) :
    finiteSupportLocalization X A n (finiteSupportContribution X A hA n x α) =
      Pi.single x α := by
  change (finiteSupportLocalizationEquiv X A hA n)
    ((finiteSupportLocalizationEquiv X A hA n).symm (Pi.single x α)) = _
  exact LinearEquiv.apply_symm_apply _ _

end HodgeLean.Foundations.Motives
