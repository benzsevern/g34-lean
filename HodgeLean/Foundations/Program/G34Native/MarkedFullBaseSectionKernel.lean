module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSectionKernelProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSubgroupComparison

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyExactness
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyDefs

/-! Implication from the powered section relators to the based reflection descent on the
full moving complement. -/

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter
local notation "href" => GaloisCurveCover.puncturedMap_isQuotientCoveringMap (Dref)
local notation "centreMap" =>
  (FundamentalGroup.map (includeCentre referenceParameter) yref :
    FundamentalGroup (GaloisCurveCover.puncturedBase (centreCover referenceParameter)) yref →*
      FundamentalGroup Configuration referenceConfiguration)
local notation "sectionMap" =>
  (FundamentalGroup.map infinitySection referenceParameter :
    FundamentalGroup (boundary_punctured 17) referenceParameter →*
      FundamentalGroup Configuration referenceConfiguration)

/-- The kernel of the fibre-to-section-quotient map is generated normally by the lifts
of the section commutators. Lifts of the identity include the kernel of the fibre map.
Source: `HodgeLean.Foundations.Library.Hurwitz.factor_of_range_eq_ker` and Mathlib
`QuotientGroup.eq_one_iff`. -/
theorem sectionQuotient_ker_eq_normalClosure_sectionRelators
    {A B C : Type*} [Group A] [Group B] [Group C]
    (i : A →* B) (p : B →* C) (s : C →* B)
    (hs : p.comp s = MonoidHom.id C) (hexact : i.range = p.ker) :
    ((QuotientGroup.mk' (Subgroup.normalClosure (s.range : Set B))).comp i).ker =
      Subgroup.normalClosure (sectionRelators i s) :=
  sectionQuotient_ker_eq_normalClosure_sectionRelators_aux i p s hs hexact

example {A B C : Type*} [Group A] [Group B] [Group C]
    (i : A →* B) (p : B →* C) (s : C →* B)
    (hs : p.comp s = MonoidHom.id C) (hexact : i.range = p.ker) :
    ((QuotientGroup.mk' (Subgroup.normalClosure (s.range : Set B))).comp i).ker =
      Subgroup.normalClosure (sectionRelators i s) :=
  sectionQuotient_ker_eq_normalClosure_sectionRelators i p s hs hexact

/-- Every lifted section commutator lies in the kernel of a homomorphism that
is invariant under section conjugation on a generating family.
Source: Mathlib `Subgroup.closure_le` and the subgroup of conjugates with equal image. -/
theorem sectionRelator_map_eq_one
    {A B C G J : Type*} [Group A] [Group B] [Group C] [Group G]
    (i : A →* B) (s : C →* B) (m : A →* G)
    (γ : J → A)
    (hgen : Subgroup.closure (Set.range γ) = ⊤)
    (hker_i : i.ker ≤ m.ker)
    (hreturn : ∀ (b : C) (j : J), ∃ a : A,
      i a = s b * i (γ j) * (s b)⁻¹ ∧ m a = m (γ j))
    (r : A) (hr : r ∈ sectionRelators i s) :
    m r = 1 :=
  sectionRelator_map_eq_one_aux i s m γ hgen hker_i hreturn r hr

example
    {A B C G J : Type*} [Group A] [Group B] [Group C] [Group G]
    (i : A →* B) (s : C →* B) (m : A →* G)
    (γ : J → A)
    (hgen : Subgroup.closure (Set.range γ) = ⊤)
    (hker_i : i.ker ≤ m.ker)
    (hreturn : ∀ (b : C) (j : J), ∃ a : A,
      i a = s b * i (γ j) * (s b)⁻¹ ∧ m a = m (γ j))
    (r : A) (hr : r ∈ sectionRelators i s) :
    m r = 1 :=
  sectionRelator_map_eq_one i s m γ hgen hker_i hreturn r hr

section

-- Elaborate both factors in the reference group before searching for multiplication.
local infixl:70 (priority := high) " * " =>
  @Mul.mul (FundamentalGroup Configuration referenceConfiguration) _

/-- The two relator statements supply the kernel premise of reference reflection descent.
Source: `parameterProjection_section`, `referenceFibre_range_eq_ker` and
Mathlib `Subgroup.normalClosure_le_normal`. -/
theorem reference_reflection_kernel
    (x : (Dref).puncturedMap ⁻¹' {yref})
    (γ : Fin 20 → FundamentalGroup (Dref).puncturedBase yref)
    (hgen : Subgroup.closure (Set.range γ) = ⊤)
    (hker_i : (centreMap).ker ≤ ((href).fundamentalGroupToMulOpposite x).ker)
    (hreturn : ∀ (b : FundamentalGroup (boundary_punctured 17) referenceParameter)
        (j : Fin 20), ∃ a : FundamentalGroup (Dref).puncturedBase yref,
      centreMap a = sectionMap b * centreMap (γ j) * (sectionMap b)⁻¹ ∧
      ((href).fundamentalGroupToMulOpposite x) a =
        ((href).fundamentalGroupToMulOpposite x) (γ j)) :
    referenceSectionQuotientMap.ker ≤ ((href).fundamentalGroupToMulOpposite x).ker := by
  have h := sectionQuotient_ker_eq_normalClosure_sectionRelators centreMap
    (FundamentalGroup.map referenceParameterProjection referenceConfiguration) sectionMap
    parameterProjection_section referenceFibre_range_eq_ker
  change referenceSectionQuotientMap.ker = _ at h
  rw [h]
  exact Subgroup.normalClosure_le_normal
    (fun r hr ↦ sectionRelator_map_eq_one centreMap sectionMap
      ((href).fundamentalGroupToMulOpposite x) γ hgen hker_i hreturn r hr)

/-- Generation, centre-map kernel inclusion and based return for the reference sheet
supply the descent premise of the global subgroup comparison.
Source: `referenceReflectionDescent` and its centre and infinity equations. -/
theorem reference_reflection_hdescent
    (x : (Dref).puncturedMap ⁻¹' {yref})
    (γ : Fin 20 → FundamentalGroup (Dref).puncturedBase yref)
    (hgen : Subgroup.closure (Set.range γ) = ⊤)
    (hker_i : (centreMap).ker ≤ ((href).fundamentalGroupToMulOpposite x).ker)
    (hreturn : ∀ (b : FundamentalGroup (boundary_punctured 17) referenceParameter)
        (j : Fin 20), ∃ a : FundamentalGroup (Dref).puncturedBase yref,
      centreMap a = sectionMap b * centreMap (γ j) * (sectionMap b)⁻¹ ∧
      ((href).fundamentalGroupToMulOpposite x) a =
        ((href).fundamentalGroupToMulOpposite x) (γ j)) :
    ∃ ρ : FundamentalGroup Configuration referenceConfiguration →* PrintedReflectionGroupᵐᵒᵖ,
      ρ.comp centreMap = (href).fundamentalGroupToMulOpposite x ∧ ρ.comp sectionMap = 1 :=
  ⟨referenceReflectionDescent x referenceSectionQuotientMap_surjective
      (reference_reflection_kernel x γ hgen hker_i hreturn),
    referenceReflectionDescent_comp_centre x _ _, referenceReflectionDescent_comp_infinity x _ _⟩

example
    (x : (Dref).puncturedMap ⁻¹' {yref})
    (γ : Fin 20 → FundamentalGroup (Dref).puncturedBase yref)
    (hgen : Subgroup.closure (Set.range γ) = ⊤)
    (hker_i : (centreMap).ker ≤ ((href).fundamentalGroupToMulOpposite x).ker)
    (hreturn : ∀ (b : FundamentalGroup (boundary_punctured 17) referenceParameter)
        (j : Fin 20), ∃ a : FundamentalGroup (Dref).puncturedBase yref,
      centreMap a = sectionMap b * centreMap (γ j) * (sectionMap b)⁻¹ ∧
      ((href).fundamentalGroupToMulOpposite x) a =
        ((href).fundamentalGroupToMulOpposite x) (γ j)) :
    (referenceReflectionDescent x referenceSectionQuotientMap_surjective
      (reference_reflection_kernel x γ hgen hker_i hreturn)).comp centreMap =
        (href).fundamentalGroupToMulOpposite x :=
  referenceReflectionDescent_comp_centre x _ _

example
    (x : (Dref).puncturedMap ⁻¹' {yref})
    (γ : Fin 20 → FundamentalGroup (Dref).puncturedBase yref)
    (hgen : Subgroup.closure (Set.range γ) = ⊤)
    (hker_i : (centreMap).ker ≤ ((href).fundamentalGroupToMulOpposite x).ker)
    (hreturn : ∀ (b : FundamentalGroup (boundary_punctured 17) referenceParameter)
        (j : Fin 20), ∃ a : FundamentalGroup (Dref).puncturedBase yref,
      centreMap a = sectionMap b * centreMap (γ j) * (sectionMap b)⁻¹ ∧
      ((href).fundamentalGroupToMulOpposite x) a =
        ((href).fundamentalGroupToMulOpposite x) (γ j)) :
    sheetSubgroup.comap centreMap =
      (MulAction.stabilizer PrintedReflectionGroupᵐᵒᵖ (1 : PrintedReflectionGroupᵐᵒᵖ)).comap
        ((href).fundamentalGroupToMulOpposite x) :=
  MarkedFullBaseSubgroupComparison.reference_sheet_subgroup_eq_stabilizer x
    (hdescent := reference_reflection_hdescent x γ hgen hker_i hreturn)

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
