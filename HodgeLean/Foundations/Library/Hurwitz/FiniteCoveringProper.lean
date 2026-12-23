module
-- shake: keep-all

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.LocalAtTarget

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases

/-! Implication from finite covering fibres to properness. -/

public section

open Set Topology TopologicalSpace

namespace HodgeLean.Foundations.Library.Hurwitz

/-- A covering map with finite fibres is proper, including when some fibres are empty.
Source: Mathlib's `IsEvenlyCovered`, `IsOpenCover.isClosedMap_iff_restrictPreimage`,
and `isClosedMap_fst_of_compactSpace`. -/
theorem finiteCovering_isProperMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (hf : IsCoveringMap f) (hfinite : ∀ x, (f ⁻¹' {x}).Finite) :
    IsProperMap f := by
  classical
  have hcontinuous : Continuous f := hf.continuous
  choose hd U hx hU hfU e he using hf
  have hcover : IsOpenCover (fun x ↦ (⟨U x, hU x⟩ : Opens X)) :=
    IsOpenCover.of_sets hU (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hx x⟩)
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hcontinuous, hcover.isClosedMap_iff_restrictPreimage.mpr ?_,
      fun x ↦ (hfinite x).isCompact⟩
  intro x
  let : Finite (f ⁻¹' {x}) := (hfinite x).to_subtype
  have hprojection : (U x).restrictPreimage f = Prod.fst ∘ e x := by
    funext z
    exact Subtype.ext (he x z).symm
  change IsClosedMap ((U x).restrictPreimage f)
  rw [hprojection]
  exact isClosedMap_fst_of_compactSpace.comp (e x).isClosedMap

-- Over 3 the sheet labels 0 and 1 give different points. The inverse image of [2, 4]
-- is the product of the interval with the two labels and is compact by the product lemma.
example :
    ((Prod.fst : ℝ × Fin 2 → ℝ) ⁻¹' {3}) = ({3} : Set ℝ) ×ˢ ({0, 1} : Set (Fin 2)) ∧
    ((3, 0) : ℝ × Fin 2) ≠ (3, 1) ∧
    ((Prod.fst : ℝ × Fin 2 → ℝ) ⁻¹' Icc 2 4) = Icc 2 4 ×ˢ (univ : Set (Fin 2)) ∧
    IsCompact ((Prod.fst : ℝ × Fin 2 → ℝ) ⁻¹' Icc 2 4) := by
  have hlabels : ({0, 1} : Set (Fin 2)) = univ := by
    apply eq_univ_of_forall
    intro i
    fin_cases i <;> decide
  have hinterval : ((Prod.fst : ℝ × Fin 2 → ℝ) ⁻¹' Icc 2 4) =
      Icc 2 4 ×ˢ (univ : Set (Fin 2)) := by
    ext z
    simp
  refine ⟨?_, ?_, hinterval, hinterval.symm ▸ isCompact_Icc.prod isCompact_univ⟩
  · rw [hlabels]
    ext z
    simp
  · intro he
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd he)

end HodgeLean.Foundations.Library.Hurwitz
