module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseLoopFactorizationProofs
import Mathlib.GroupTheory.Perm.Sign

/-! Implication from exactness of the moving punctured-sphere bundle to factorization
at its reference fibre and infinity section. Reflection monodromy descent
still requires a kernel comparison. -/

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

section

-- Elaborate both factors in the reference group before searching for multiplication.
local infixl:70 (priority := high) " * " =>
  @Mul.mul (FundamentalGroup Configuration referenceConfiguration) _

/-- Every based configuration loop factors through the reference fibre and infinity section.
Source: `parameterProjection_section` and `referenceFibre_range_eq_ker` in
`MarkedFullBaseReferenceMonodromyExactness`, and
`HodgeLean.Foundations.Library.Hurwitz.factor_of_range_eq_ker` in `SectionQuotient`. -/
theorem referencePoweredLoops_factor
    (g : FundamentalGroup Configuration referenceConfiguration) :
    ∃ a : FundamentalGroup (centreCover referenceParameter).puncturedBase
        (centreInfinity referenceParameter),
      g =
        FundamentalGroup.map (includeCentre referenceParameter)
          (centreInfinity referenceParameter) a *
        FundamentalGroup.map infinitySection referenceParameter
          (FundamentalGroup.map referenceParameterProjection
            referenceConfiguration g) :=
  referencePoweredLoops_factor_aux g

example
    (g : FundamentalGroup Configuration referenceConfiguration) :
    ∃ a : FundamentalGroup (centreCover referenceParameter).puncturedBase
        (centreInfinity referenceParameter),
      g =
        FundamentalGroup.map (includeCentre referenceParameter)
          (centreInfinity referenceParameter) a *
        FundamentalGroup.map infinitySection referenceParameter
          (FundamentalGroup.map referenceParameterProjection
            referenceConfiguration g) :=
  referencePoweredLoops_factor g

end

-- The sign projection has a section sending the negative sign to (0 1).
example :
    let t := Equiv.swap (0 : Fin 3) 1
    let r := t * Equiv.swap (1 : Fin 3) 2
    let s := fun e : ℤˣ ↦ if e = -1 then t else 1
    let g := r * t
    Equiv.Perm.sign r = 1 ∧
      g 0 = 2 ∧
      (r * s (Equiv.Perm.sign g)) 0 = 2 ∧
      (s (Equiv.Perm.sign g) * r) 0 = 0 ∧
      g ≠ s (Equiv.Perm.sign g) * r := by
  dsimp only
  have ht := Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide)
  have hr : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by
    rw [Equiv.Perm.sign_mul, ht, Equiv.Perm.sign_swap (show (1 : Fin 3) ≠ 2 by decide)] <;>
      decide +kernel
  have hg : Equiv.Perm.sign ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) *
      Equiv.swap 0 1) = -1 := by
    rw [Equiv.Perm.sign_mul, hr, ht, one_mul]
  simp only [hg, if_pos rfl]
  refine ⟨hr, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have hzero := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
  change (2 : Fin 3) = 0 at hzero
  exact (by decide : (2 : Fin 3) ≠ 0) hzero

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
