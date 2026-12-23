module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.CompactFibreOfFinitePatchesDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreDefs
import HodgeLean.Foundations.Program.G34Native.CompactFibrePatchPremisesProofs

import Mathlib.Tactic.NormNum

/-! Implication from the global covering and printed monodromy agreement to the
three assembly inputs for compactness of the marked fibre. -/

public section

noncomputable section

open Set HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.CompactFibreOfFinitePatches

open MarkedFullBaseChart (position)
open MarkedFullBaseGlobalSheet (powered_positions_separated radius referenceParameter sheetSubgroup)

local notation "B" => boundary_punctured 17

/-- The preimage of the sphere with the open branch windows removed is compact in the attached fibre.
Source: `finiteCovering_isProperMap`, `IsProperMap.isCompact_preimage`, and the based vertical covering comparison. -/
theorem regularRegion_isCompact
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    IsCompact (regularRegion b) :=
  regularRegion_isCompact_aux hcover h b

-- Compute membership on the regular infinity sheet and compactness on the sphere side.
example :
    (⟨attach (.inl (PathSubgroupCover.sheet sheetSubgroup (infinityPath referenceParameter))),
      rfl⟩ : CompactFibre referenceParameter) ∈ regularRegion referenceParameter ∧
    IsCompact (⋃ j, branchWindow referenceParameter j)ᶜ := by
  constructor
  · change (OnePoint.infty : OnePoint ℂ) ∉ ⋃ j, branchWindow referenceParameter j
    rintro hm
    obtain ⟨j, z, _, hz⟩ := mem_iUnion.mp hm
    exact OnePoint.coe_ne_infty z hz
  · exact (isOpen_iUnion fun _ ↦ OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).isClosed_compl.isCompact

/-- The distinct closed half-disc images are finite. The branch label and a sheet over a fixed
nonzero point in that branch window index the images, with repetitions from rotations allowed.
Source: the degree-two charts of `Patch.over_base` and `PrintedReflectionGroup` finiteness. -/
theorem canonicalPatches_finite
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (canonicalPatches b).Finite :=
  canonicalPatches_finite_aux hcover h b

/-- Each point over an open branch window belongs to a canonical closed half-disc image.
This includes the filled point of a germ represented in a chart centred at another parameter.
Source: `patch_through_marked_sheet`, the squared coordinate in `baseMap_patchMap`,
and equality of the vertical germs in `pointLabel`. -/
theorem canonicalPatches_cover_compl
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    ∀ y ∉ regularRegion b, ∃ K ∈ canonicalPatches b, y ∈ K :=
  canonicalPatches_cover_compl_aux hcover h b

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.CompactFibreOfFinitePatches
