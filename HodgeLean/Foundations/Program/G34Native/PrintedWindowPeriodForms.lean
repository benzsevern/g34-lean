module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HolomorphicFamilyPeriods
public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesKernel
public import HodgeLean.Foundations.Program.G34Native.PrintedWindowPlumbing
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGaussManinTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodKernelMatrices

/-! # Unit 4 on the printed full-base family

Implication from `HasPrintedWindowHurwitzFamilies` (a Hurwitz
family atlas on the printed window totals) to `HasLocalHolomorphicPeriodForms`, and from there to
`hmat` (`HasLocalPeriodKernelMatrices`) and `hhol` (the ambient Jacobian filtration is a
holomorphic subbundle). The frame comes from the plumbing datum of i.2–i.3
(`printed_window_plumbing`) through the extension of ii.2
(`relForm_extension_of_plumbing_of_finrank`) and the frame assembly
`exists_local_relForm_frame_of_extension`; the flat cycles come from unit 2 (`compactMove` is a
chart-walk move, `compactMove_isChartWalkMove`); the holomorphy of the periods is the general
unit 4 statement `flatSection_period_isHolomorphicOn`. Unit i.1 itself (its chart sub-units 1b
and 1c) is not claimed here. -/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas
open HodgeLean.Foundations.Program.HolomorphicRelativeFrames
open HodgeLean.Foundations.Program.HolomorphicFamilyPeriods
open HodgeLean.Foundations.Program.G34Native.PrintedWindowHurwitzFamily
open HodgeLean.Foundations.Program.G34Native.PrintedWindowRelativeFrames
open HodgeLean.Foundations.Program.G34Native.PrintedWindowPlumbing
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGaussManinTransport
open HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodKernelMatrices

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowPeriodForms

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily
  printedCommonWindow)
open MarkedFullBaseGlobalSheet (centreCover)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedFullBaseAmbientHolomorphic (HasLocalPeriodKernelMatrices)
open PrintedWindowHolomorphicFamily (printed_window_simplyConnected)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "F" => printedCommonWindowFamily hcover hmono

set_option maxHeartbeats 400000 in
private theorem printed_flat_period_holomorphic
    {W U : Set (boundary_punctured 17)} (hW : IsOpen W) (hUo : IsOpen U)
    (hU : IsSimplyConnected U) (hUW : U ⊆ W) {c : boundary_punctured 17} (hc : c ∈ U)
    (A : HolomorphicFamilyAtlas (Fin 17 → ℂ) (fun b : W ↦ b.val.val)
      (restrictProjection (F).projection W) (fun b : W ↦ (centreCover b.val).C)
      (fun b ↦ restrictFibre (F).projection W b ((F).fibre b.val)))
    (θ : relForm A (Subtype.val ⁻¹' U))
    (φ : ∀ b : boundary_punctured 17, b3_HolForm ℂ (centreCover b).C)
    (hφ : ∀ b (hb : b ∈ U), φ b = relFormAt θ ⟨b, hUW hb⟩)
    (v : (fullBasePeriods hcover hmono walks).cFiber c) :
    b2_IsHolomorphicOn (Fin 17 → ℂ) (fun b ↦ b3_cplxPeriod ℂ (centreCover b).C
      (LocalPeriodKernelMatrices.flatSection (fullBasePeriods hcover hmono walks)
        U hU ⟨c, hc⟩ v b) (φ b)) U := by
  exact flatSection_period_isHolomorphicOn (E := Fin 17 → ℂ) (π := (F).projection) centreCover
    (F).fibre (fun b ↦ CommonPrymVariation.periodMark (centreCover b))
    (fun b γ ↦ CommonPrymVariation.periodMark_loopClass (centreCover b) γ)
    (@compactMove F walks) (compactMove_continuation_laws F walks).1
    (fun p q z ↦ (compactMove_continuation_laws F walks).2.1 p q z)
    (compactMove_isChartWalkMove F walks) (cover_products F) hW A hUo hU hUW hc θ φ hφ v

set_option maxHeartbeats 400000 in
private theorem printed_window_relative_frame
    (h : HasPrintedWindowHurwitzFamilies hcover hmono) (c : boundary_punctured 17) :
    ∃ (U : Set (boundary_punctured 17)) (_hUo : IsOpen U) (hcU : c ∈ U)
      (A : HolomorphicFamilyAtlas (Fin 17 → ℂ) (fun b : U ↦ b.val.val)
        (restrictProjection (F).projection U) (fun b : U ↦ (centreCover b.val).C)
        (fun b ↦ restrictFibre (F).projection U b ((F).fibre b.val)))
      (V : Set U), IsOpen V ∧ (⟨c, hcU⟩ : U) ∈ V ∧
      ∃ (g : ℕ) (θ : Fin g → relForm A V),
        ∀ b ∈ V, Submodule.span ℂ (Set.range fun k ↦ relFormAt (θ k) b) = ⊤ := by
  classical
  obtain ⟨U, hUo, _hUs, hcU, _hUW, A, _ρ, D, _idx, V, _hρ, hV, hcV, _hD, _hidx, P, _hP⟩ :=
    printed_window_plumbing hcover hmono h c
  have hβ := window_coordinate_isOpenEmbedding hUo
  have hrank := holForm_finrank_eventually_eq_of_homeomorph
    (window_fibres_locally_homeomorphic hcover hmono U ⟨c, hcU⟩)
  obtain ⟨V₁, hV₁o, hcV₁, g, θ, hθ⟩ := exists_local_relForm_frame_of_extension
    A.toHolomorphicFamilyAtlas hβ
    (fun η ↦ by
      obtain ⟨V', hV'o, hcV', -, θ', hθ'⟩ :=
        relForm_extension_of_plumbing_of_finrank A.toHolomorphicFamilyAtlas hβ hV P hcV hrank η
      exact ⟨V', hV'o, hcV', θ', hθ'⟩)
    (hrank.mono fun _ hb ↦ hb.le)
  exact ⟨U, hUo, hcU, A.toHolomorphicFamilyAtlas, V₁, hV₁o, hcV₁, g, θ, hθ⟩

set_option maxHeartbeats 400000 in
/-- **Unit 4 on G34: local holomorphic period forms from unit i.1.** Given Hurwitz family atlases
on the printed window totals, every `c` has an open simply connected `U ⊆ W c` containing `c` and
finitely many forms `ω_k(b)` spanning `Ω¹(C_b)` for `b ∈ U`, restrictions of relative
holomorphic forms (the plumbing frame), whose periods over every flat section of
`fullBasePeriods` are holomorphic on `U`.
Source: `printed_window_plumbing`, `relForm_extension_of_plumbing_of_finrank`,
`exists_local_relForm_frame_of_extension`, `window_holForm_finrank_le`,
`holForm_finrank_eventually_eq_of_homeomorph`, `window_fibres_locally_homeomorphic`,
`printed_window_simplyConnected`, `flatSection_period_isHolomorphicOn`, `cover_products`,
`compactMove_isChartWalkMove`, `CommonPrymVariation.periodMark_loopClass`; weil-qsqrt3 v1.5,
§8.2, paragraph before Lemma 8.3 (TeX l. 494: the lifted period map is holomorphic on the
punctured polydisc, input to Schmid (4.12); checked against source), base as in Lemma 8.2 (§8.1,
TeX l. 475); Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90
(1968), §1 (citation not checked against the text). -/
theorem printed_window_period_forms (h : HasPrintedWindowHurwitzFamilies hcover hmono) :
    HasLocalHolomorphicPeriodForms hcover hmono walks := by
  classical
  intro c
  obtain ⟨U, hUo, hcU, A, V₁, hV₁o, hcV₁, g, θ, hθ⟩ :=
    printed_window_relative_frame hcover hmono h c
  obtain ⟨U₂, hU₂o, hU₂s, hcU₂, hU₂sub⟩ := printed_window_simplyConnected hcover hmono c
    (hUo.isOpenMap_subtype_val V₁ hV₁o) ⟨⟨c, hcU⟩, hcV₁, rfl⟩
  have hU₂U : U₂ ⊆ U := fun b hb ↦ by
    obtain ⟨b', _, rfl⟩ := (hU₂sub hb).1
    exact b'.property
  have hU₂V₁ : (Subtype.val ⁻¹' U₂ : Set U) ⊆ V₁ := fun b hb ↦ by
    obtain ⟨b', hb', hbb'⟩ := (hU₂sub hb).1
    rwa [← Subtype.ext hbb']
  let φ : Fin g → ∀ b : boundary_punctured 17, b3_HolForm ℂ (centreCover b).C :=
    fun k b ↦ if hb : b ∈ U then relFormAt (θ k) ⟨b, hb⟩ else 0
  have hφ : ∀ k b (hb : b ∈ U₂), φ k b = relFormAt (θ k) ⟨b, hU₂U hb⟩ := fun k b hb ↦
    dif_pos (hU₂U hb)
  refine ⟨U₂, hU₂s, hcU₂, hU₂o, fun b hb ↦ (hU₂sub hb).2, g, φ, fun b hb ↦ ?_, fun k v ↦ ?_⟩
  · have he : (fun k ↦ φ k b) = fun k ↦ relFormAt (θ k) ⟨b, hU₂U hb⟩ :=
      funext fun k ↦ hφ k b hb
    rw [he]
    exact hθ ⟨b, hU₂U hb⟩ (hU₂V₁ hb)
  · let θU : relForm A (Subtype.val ⁻¹' U₂) :=
      ⟨(θ k).val, relForm_mono A hU₂V₁ (θ k).property⟩
    exact printed_flat_period_holomorphic hcover hmono walks hUo hU₂o hU₂s hU₂U hcU₂
      A θU (φ k) (hφ k) v

example (h : HasPrintedWindowHurwitzFamilies hcover hmono) (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), c ∈ U ∧ IsOpen U ∧ U ⊆ printedCommonWindow c := by
  obtain ⟨U, _, hc, hUo, hsub, _⟩ := printed_window_period_forms hcover hmono walks h c
  exact ⟨U, hc, hUo, hsub⟩

/-- **`hmat` from unit i.1.** Local period-kernel matrices of the printed full-base family.
Source: `printed_window_period_forms`,
`MarkedFullBasePeriodKernelMatrices.full_base_period_kernel_matrices_of_forms`. -/
theorem full_base_period_kernel_matrices_of_hurwitz
    (h : HasPrintedWindowHurwitzFamilies hcover hmono) :
    HasLocalPeriodKernelMatrices hcover hmono walks :=
  full_base_period_kernel_matrices_of_forms hcover hmono walks
    (printed_window_period_forms hcover hmono walks h)

example (h : HasPrintedWindowHurwitzFamilies hcover hmono) :
    HasLocalPeriodKernelMatrices hcover hmono walks :=
  full_base_period_kernel_matrices_of_hurwitz hcover hmono walks h

/-- **`hhol` from unit i.1.** The ambient Jacobian filtration of the printed full-base family is
a holomorphic subbundle.
Source: `printed_window_period_forms`,
`MarkedFullBasePeriodKernelMatrices.full_base_ambient_holomorphic_of_forms`. -/
theorem full_base_ambient_holomorphic_of_hurwitz
    (h : HasPrintedWindowHurwitzFamilies hcover hmono) :
    (fullBasePeriods hcover hmono walks).IsHolomorphicSubbundle (Fin 17 → ℂ)
      (CommonPrymVariation.filtration fullBaseIndex) :=
  full_base_ambient_holomorphic_of_forms hcover hmono walks
    (printed_window_period_forms hcover hmono walks h)

example (h : HasPrintedWindowHurwitzFamilies hcover hmono) :
    (fullBasePeriods hcover hmono walks).IsHolomorphicSubbundle (Fin 17 → ℂ)
      (CommonPrymVariation.filtration fullBaseIndex) :=
  full_base_ambient_holomorphic_of_hurwitz hcover hmono walks h

end

end HodgeLean.Foundations.Program.G34Native.PrintedWindowPeriodForms
