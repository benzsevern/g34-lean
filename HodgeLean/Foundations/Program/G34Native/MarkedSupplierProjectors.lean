module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectorsProofs

/-!
The reference calculation gives the ranks on the marked cover periods.
The integral projector equation applies to the subgroup terms selected there.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors

/-- The reference subgroup-character multiplicities are unchanged on the marked covers.
Source: Chevalley–Weil; `GaloisCurveCover.top_multiplicity` and `printedComponent_conjugacy`. -/
theorem rank_eq_reference (s : PrintedCoverIndex) (b : Fin expansion.size) :
    rank s b = rank printedCoverBase b :=
  rank_eq_reference_aux s b

/-- The integral numerator acts as a projector scaled by the subgroup order.
Source: Serre, Linear Representations of Finite Groups, §6; Ramanujan’s divisor formula. -/
theorem cyclotomicCoefficient_square {G Λ : Type} [Group G] [Fintype G] [AddCommGroup Λ]
    (H : Subgroup G) (χ : H →* ℂˣ) (σ : G →* AddMonoid.End Λ) :
    integralAction σ (cyclotomicCoefficient H χ) *
      integralAction σ (cyclotomicCoefficient H χ) =
      Nat.card H • integralAction σ (cyclotomicCoefficient H χ) :=
  cyclotomicCoefficient_square_aux H χ σ

attribute [local instance] Classical.decEq

example (s : PrintedCoverIndex) (b : Fin expansion.size) (hb : b ∈ support) :
    0 < rank s b := by
  rw [rank_eq_reference s b]
  exact ((Finset.mem_filter.mp hb).2).2.2

example {G Λ : Type} [Group G] [Fintype G] [AddCommGroup Λ]
    (H : Subgroup G) (χ : H →* ℂˣ) (σ : G →* AddMonoid.End Λ) (x : Λ) :
    let a := integralAction σ (cyclotomicCoefficient H χ)
    a (a x) = Nat.card H • a x :=
  congrArg (fun f : AddMonoid.End Λ => f x) (cyclotomicCoefficient_square H χ σ)

/-- Filter the chosen Brauer expansion in the actual occurring coordinates.
Source: G34 v1.5, Theorem 5.1, removal of real and zero-rank terms. -/
theorem retained_identity (s : PrintedCoverIndex) : RetainedIdentity s :=
  retained_identity_aux s

example (s : PrintedCoverIndex) : RetainedIdentity s :=
  retained_identity s

end HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
