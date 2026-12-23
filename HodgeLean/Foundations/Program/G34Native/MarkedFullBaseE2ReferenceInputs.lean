module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2ReferenceInputsProofs
import Mathlib.Data.Fintype.Perm

/-! Implication from the Appendix slit presentation and inverse radial transport
to the generation and centre-kernel inputs of the reference descent. -/

public section

open Topology HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
  (centreCover centreInfinity includeCentre referenceConfiguration referenceParameter)
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection parameterMeridian)
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
  (poweredAppendixClasses)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

/-- The actual powered Appendix tuple generates the reference fibre group.
Source: G34 v1.5, Appendix A, `appendix_source_classes_compare`, and
`peripheral_presentation_generates`. -/
theorem reference_powered_appendix_generates :
    Subgroup.closure (Set.range poweredAppendixClasses) = ⊤ :=
  reference_powered_appendix_generates_aux

example :
    let t := Equiv.swap false true
    let a : Fin 2 → Equiv.Perm Bool := fun _ ↦ t
    Subgroup.closure (Set.range a) = ⊤ ∧ t false = true ∧ t ≠ 1 := by
  dsimp only
  refine ⟨top_unique (fun g _ ↦ ?_), by decide, by decide⟩
  rcases (show ∀ p : Equiv.Perm Bool, p = 1 ∨ p = Equiv.swap false true by
    decide +kernel) g with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure ⟨0, rfl⟩

/-- A centre loop killed in the moving complement has trivial monodromy.
Source: `rtc_square_sphere` and `rtc_family_inverse`, applied to a nullhomotopy
of the included centre loop. -/
theorem reference_centre_kernel_le_monodromy
    (x : (centreCover referenceParameter).puncturedMap ⁻¹' {centreInfinity referenceParameter}) :
    (FundamentalGroup.map (includeCentre referenceParameter) (centreInfinity referenceParameter) :
      FundamentalGroup (centreCover referenceParameter).puncturedBase
        (centreInfinity referenceParameter) →* FundamentalGroup Configuration
        referenceConfiguration).ker ≤
      ((GaloisCurveCover.puncturedMap_isQuotientCoveringMap (centreCover referenceParameter))
        |>.fundamentalGroupToMulOpposite x).ker :=
  reference_centre_kernel_le_monodromy_aux x

example :
    let m := MonoidHom.id (Equiv.Perm Bool)
    let i := m.prod m
    let t := Equiv.swap false true
    i.ker = ⊥ ∧ m.ker = ⊥ ∧
      (i t).1 false = true ∧ (i t).2 true = false ∧ m t false = true := by
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · exact le_antisymm
      (fun g hg ↦ Subgroup.mem_bot.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp hg))) bot_le
  · exact le_antisymm
      (fun g hg ↦ Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp hg)) bot_le

section Consumer

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter
set_option quotPrecheck false in
local notation "Fibre" => FundamentalGroup (Dref).puncturedBase yref
local notation "Total" => FundamentalGroup Configuration referenceConfiguration
local notation "Base" => FundamentalGroup (boundary_punctured 17) referenceParameter
local notation "centreMap" => (FundamentalGroup.map (includeCentre referenceParameter) yref :
  Fibre →* Total)
local notation "sectionMap" => (FundamentalGroup.map infinitySection referenceParameter :
  Base →* Total)
set_option quotPrecheck false in
local notation "M(" x ")" =>
  (GaloisCurveCover.puncturedMap_isQuotientCoveringMap (centreCover referenceParameter))
    |>.fundamentalGroupToMulOpposite x

-- Elaborate both factors in the reference group before searching for multiplication.
local infixl:70 (priority := high) " * " => @Mul.mul (Total) _

example (x : (Dref).puncturedMap ⁻¹' {yref})
    (hreturn : ∀ (b : Base) (j : Fin 20), ∃ a : Fibre,
      centreMap a = sectionMap b * centreMap (poweredAppendixClasses j) * (sectionMap b)⁻¹ ∧
      M(x) a = M(x) (poweredAppendixClasses j)) :
    let hker := reference_reflection_kernel x poweredAppendixClasses
      (hgen := reference_powered_appendix_generates)
      (hker_i := reference_centre_kernel_le_monodromy x) hreturn
    referenceReflectionDescent x referenceSectionQuotientMap_surjective (hker := hker)
      (FundamentalGroup.fromPath ⟦parameterMeridian 0⟧) = 1 := by
  intro hker
  exact DFunLike.congr_fun
    (referenceReflectionDescent_comp_infinity x referenceSectionQuotientMap_surjective hker)
    (FundamentalGroup.fromPath ⟦boundary_loop (fun _ ↦ markedRootPlumbingReference) 0⟧)

end Consumer

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
