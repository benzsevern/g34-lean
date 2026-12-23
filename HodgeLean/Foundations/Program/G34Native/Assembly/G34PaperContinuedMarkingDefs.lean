module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodDefs

/-! # Continuation of the seed period lattice in a fixed product -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperContinuedMarking

open G34PaperHmwc G34PaperLocalMarkedPeriod

local notation "I" => ((Fin 4 ⊕ Fin 4) × Fin 2)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "E" => weil_period_E (weil_period_diag 3 1)
local notation "O" => QuadraticAlgebra ℤ (-3) 0

local instance {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hn : 3 ≤ n) (x : ComplexPoint (K.paper D)) : IsIntegral (paperFibre K D hn x).left :=
  b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left

/-- Use the seed coordinates at `y` and the same product identification at `b`.
Source: Severn, G34 v1.5, `def:weiltype`, `subsec:moduli` and `lem:constancy`,
TeX 139–141, 149–151 and 209–214 (checked against source). -/
abbrev continuedLattice {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (U : Opens (ComplexPoint (K.paper D))) (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom)
    (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP)
    (b : U) : Λ ≃+ abelianPeriodLattice (paperFibre K D hn b.val) :=
  letI : IsProjective (paperFibre K D hn y.val).hom := seed.projective
  letI : IsProjective (paperFibre K D hn b.val).hom := hP b
  (seed.lattice.trans (product.lattice y).symm).trans (product.lattice b)

#print axioms continuedLattice

end HodgeLean.Foundations.Program.G34Native.G34PaperContinuedMarking
