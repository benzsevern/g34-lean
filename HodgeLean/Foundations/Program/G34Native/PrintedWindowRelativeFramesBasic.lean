module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedWindowHolomorphicFamily
public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesBasic
public import HodgeLean.Foundations.Program.PrymVariationFramesRelative

/-! The printed window projection and the local rank bound from fibre homeomorphisms. -/

public section

noncomputable section

open scoped Manifold Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HolomorphicRelativeFrames

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowRelativeFrames

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily
  printedCommonWindow)
open MarkedFullBaseGlobalSheet (centreCover)
open PrintedWindowHolomorphicFamily (HasPrintedWindowHolomorphicFamilies windowTotal
  windowProjection windowFibre printed_window_simplyConnected)

open scoped ContDiff in
/-- **The rank of `Ω¹` is locally constant where the fibres are locally homeomorphic.** If the
compact connected curves `C b` are homeomorphic to `C c` for `b` near `c`, then
`dim Ω¹(C b) = dim Ω¹(C c)` for `b` near `c` (the genus is a topological invariant).
Source: `b63e_holForm_finrank_homeomorph` (`PrymVariationFramesRelative.lean`: a homeomorphism
identifies the period lattices, of rank `2 · dim Ω¹`). -/
theorem holForm_finrank_eventually_eq_of_homeomorph {B : Type} {C : B → Type}
    [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)] [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    [TopologicalSpace B]
    [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)] [∀ b, ConnectedSpace (C b)] {c : B}
    (htriv : ∀ᶠ b in 𝓝 c, Nonempty (C b ≃ₜ C c)) :
    ∀ᶠ b in 𝓝 c,
      Module.finrank ℂ (b3_HolForm ℂ (C b)) = Module.finrank ℂ (b3_HolForm ℂ (C c)) :=
  htriv.mono fun _ ⟨h⟩ ↦ b63e_holForm_finrank_homeomorph _ _ h

open scoped ContDiff in
/-- On a constant family the hypothesis holds through the identity. -/
example {B C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C]
    [TopologicalSpace B] [T2Space C] [CompactSpace C] [ConnectedSpace C] (c : B) :
    ∀ᶠ b in 𝓝 c, Module.finrank ℂ (b3_HolForm ℂ ((fun _ : B ↦ C) b)) =
      Module.finrank ℂ (b3_HolForm ℂ ((fun _ : B ↦ C) c)) :=
  holForm_finrank_eventually_eq_of_homeomorph (C := fun _ : B ↦ C)
    (Filter.Eventually.of_forall fun _ ↦ ⟨Homeomorph.refl C⟩)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)

local notation "F" => printedCommonWindowFamily hcover hmono

/-- The base coordinate of a window, `b ↦ b ∈ ℂ¹⁷`, is an open embedding.
Source: Mathlib `IsOpen.isOpenEmbedding_subtypeVal`; `boundary_punctured` is open. -/
theorem window_coordinate_isOpenEmbedding {W : Set (boundary_punctured 17)} (hW : IsOpen W) :
    Topology.IsOpenEmbedding (fun b : W ↦ b.val.val) :=
  (boundary_punctured 17).isOpen.isOpenEmbedding_subtypeVal.comp hW.isOpenEmbedding_subtypeVal

example {W : Set (boundary_punctured 17)} (hW : IsOpen W) :
    Function.Injective (fun b : W ↦ b.val.val) :=
  (window_coordinate_isOpenEmbedding hW).injective

/-- The projection of a window total is proper: the printed family is proper
(`TopologicalCoverFamily.proper`), and so is its restriction to a preimage.
Source: `TopologicalCoverFamily.proper`, `isProperMap_restrictProjection`. -/
theorem windowProjection_isProperMap (W : Set (boundary_punctured 17)) :
    IsProperMap (windowProjection hcover hmono W) :=
  isProperMap_restrictProjection (F).proper W

example (W : Set (boundary_punctured 17)) : Continuous (windowProjection hcover hmono W) :=
  (windowProjection_isProperMap hcover hmono W).continuous

include hcover hmono in
/-- **The fibres of the printed family over a window are locally homeomorphic.** For `b` near `c`
in any window `W`, the fibre `C_b` is homeomorphic to `C_c`: through `fibre b` it is the fibre of
the total over `b`, which the product chart `local_product c` maps onto `{b} × C_c`.
Source: `TopologicalCoverFamily.local_product`, `TopologicalCoverFamily.fibre`
(`CoverFamily.lean`), `printedCommonWindowFamily` (`MarkedCompactCommonWindow.lean`); Hatcher,
*Algebraic Topology*, §4.2 (local triviality). -/
theorem window_fibres_locally_homeomorphic (W : Set (boundary_punctured 17)) (c : W) :
    ∀ᶠ b in 𝓝 c, Nonempty ((centreCover b.val).C ≃ₜ (centreCover c.val).C) := by
  obtain ⟨U, e, hU, hcU, hs, ht, hbase⟩ := (F).local_product c.val
  filter_upwards [(continuous_subtype_val.tendsto c).eventually (hU.mem_nhds hcU)] with b hb
  have hsrc : ∀ x : {x // (F).projection x = b.val}, x.val ∈ e.source := fun x ↦ by
    rw [hs]
    change (F).projection x.val ∈ U
    rw [x.property]
    exact hb
  have htgt : ∀ y : (centreCover c.val).C, (b.val, y) ∈ e.target := fun y ↦ by
    rw [ht]
    exact ⟨hb, Set.mem_univ _⟩
  have hproj : ∀ y, (F).projection (e.symm (b.val, y)) = b.val := fun y ↦ by
    rw [← hbase _ (e.map_target (htgt y)), e.right_inv (htgt y)]
  let φ : {x // (F).projection x = b.val} ≃ₜ (centreCover c.val).C :=
    { toFun := fun x ↦ (e x.val).2
      invFun := fun y ↦ ⟨e.symm (b.val, y), hproj y⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have h1 : (b.val, (e x.val).2) = e x.val :=
          Prod.ext ((hbase _ (hsrc x)).trans x.property).symm rfl
        change e.symm (b.val, (e x.val).2) = x.val
        rw [h1, e.left_inv (hsrc x)]
      right_inv := fun y ↦ by
        change (e (e.symm (b.val, y))).2 = y
        rw [e.right_inv (htgt y)]
      continuous_toFun :=
        continuous_snd.comp (e.continuousOn.comp_continuous continuous_subtype_val hsrc)
      continuous_invFun :=
        (e.continuousOn_symm.comp_continuous (continuous_const.prodMk continuous_id)
          htgt).subtype_mk _ }
  exact ⟨((F).fibre b.val).trans φ⟩

example (W : Set (boundary_punctured 17)) (c : W) :
    ∃ V ∈ 𝓝 c, ∀ b ∈ V, Nonempty ((centreCover b.val).C ≃ₜ (centreCover c.val).C) :=
  ⟨_, window_fibres_locally_homeomorphic hcover hmono W c, fun _ hb ↦ hb⟩

include hcover hmono in
/-- **The rank bound of the general frame, on the printed family.** Over any window, the dimension
of `Ω¹(C_b)` is at most (in fact equal to) that of `Ω¹(C_c)` for `b` near `c`: this is the input
`hrank` of `exists_local_relForm_frame`.
Source: `holForm_finrank_eventually_eq_of_homeomorph`, `window_fibres_locally_homeomorphic`. -/
theorem window_holForm_finrank_le (W : Set (boundary_punctured 17)) (c : W) :
    ∀ᶠ b in 𝓝 c, Module.finrank ℂ (b3_HolForm ℂ (centreCover b.val).C) ≤
      Module.finrank ℂ (b3_HolForm ℂ (centreCover c.val).C) :=
  (holForm_finrank_eventually_eq_of_homeomorph
    (window_fibres_locally_homeomorphic hcover hmono W c)).mono fun _ h ↦ h.le

example (W : Set (boundary_punctured 17)) (c : W) :
    ∀ᶠ b in 𝓝 c, Module.finrank ℂ (b3_HolForm ℂ (centreCover b.val).C) =
      Module.finrank ℂ (b3_HolForm ℂ (centreCover c.val).C) :=
  holForm_finrank_eventually_eq_of_homeomorph
    (window_fibres_locally_homeomorphic hcover hmono W c)

end

end HodgeLean.Foundations.Program.G34Native.PrintedWindowRelativeFrames

#print axioms HodgeLean.Foundations.Program.G34Native.PrintedWindowRelativeFrames.holForm_finrank_eventually_eq_of_homeomorph

#print axioms HodgeLean.Foundations.Program.G34Native.PrintedWindowRelativeFrames.window_coordinate_isOpenEmbedding

#print axioms HodgeLean.Foundations.Program.G34Native.PrintedWindowRelativeFrames.windowProjection_isProperMap

#print axioms HodgeLean.Foundations.Program.G34Native.PrintedWindowRelativeFrames.window_fibres_locally_homeomorphic

#print axioms HodgeLean.Foundations.Program.G34Native.PrintedWindowRelativeFrames.window_holForm_finrank_le
