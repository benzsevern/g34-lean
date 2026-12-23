module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.CompactFibreOfFinitePatchesDefs

import Mathlib.Tactic.NormNum

public section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Library.Hurwitz

theorem compactSpace_of_finite_compact_patches_aux {X : Type*} [TopologicalSpace X]
    (regular : Set X) (patches : Set (Set X))
    (hregular : IsCompact regular) (hfinite : patches.Finite)
    (hpatch : ∀ K ∈ patches, IsCompact K)
    (hcover : ∀ x ∉ regular, ∃ K ∈ patches, x ∈ K) :
    CompactSpace X := by
  have hpatches : IsCompact (⋃ K ∈ patches, K) :=
    hfinite.isCompact_biUnion hpatch
  have hcompact := hregular.union hpatches
  apply isCompact_univ_iff.mp
  have hall : regular ∪ (⋃ K ∈ patches, K) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ regular
    · exact Or.inl hx
    · obtain ⟨K, hK, hxK⟩ := hcover x hx
      exact Or.inr (mem_iUnion.mpr ⟨K, mem_iUnion.mpr ⟨hK, hxK⟩⟩)
  rw [hall] at hcompact
  exact hcompact

end HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.CompactFibreOfFinitePatches

theorem compactFibre_compactSpace_of_canonical_patches_aux (b : boundary_punctured 17)
    (hregular : IsCompact (regularRegion b))
    (hfinite : (canonicalPatches b).Finite)
    (hcover : ∀ y ∉ regularRegion b, ∃ K ∈ canonicalPatches b, y ∈ K) :
    CompactSpace (CompactFibre b) := by
  apply HodgeLean.Foundations.Library.Hurwitz.compactSpace_of_finite_compact_patches_aux
    (regularRegion b) (canonicalPatches b) hregular hfinite ?_ hcover
  rintro K ⟨a, u, hu, _, rfl⟩
  have himage : Subtype.val '' {z : PowerDisc.Disc | ‖z.val‖ ≤ (1 / 2 : ℝ)} =
      Metric.closedBall (0 : ℂ) (1 / 2) := by
    ext w
    rw [Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hw
      exact ⟨⟨w, hw.trans_lt (by norm_num)⟩, hw, rfl⟩
  have hdisc : IsCompact {z : PowerDisc.Disc | ‖z.val‖ ≤ (1 / 2 : ℝ)} := by
    rw [Subtype.isCompact_iff, himage]
    exact isCompact_closedBall _ _
  have hattach : Continuous (attachedFibreDisc a u hu) := by
    apply Continuous.subtype_mk
    exact continuous_coinduced_rng.comp
      (continuous_inr.comp ((continuous_sigmaMk (i := a)).comp
        (continuous_const.prodMk continuous_id)))
  exact hdisc.image hattach

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.CompactFibreOfFinitePatches
