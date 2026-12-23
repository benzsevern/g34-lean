module

public import HodgeLean.Foundations.Program.G34Native.Assembly.RetainedMarkNonchoice

/-! # The positive region of the punctured unit polydisc (flat-marking unit FM-2a)

* `posPart`: the points `b` of the punctured unit polydisc `boundary_punctured 17` whose
  coordinates all have positive real part. It is open (`posPart_isOpen`) and simply connected
  (`posPart_isSimplyConnected`): its image in `ℂ¹⁷` is convex (`posPart_image_convex`, from
  `G34RetainedMarkNonchoice.segment_mem`) and non-empty, hence contractible.
* `unitPath_class_eq_classIn`: the homotopy class of the straight segment `unitPath hu` from the
  reference `ref = boundaryAnchor D` of the slit datum to the rescaled point `unitBase hu` is the
  class `d1_LocalSystem.classIn posPart _ ref (unitBase hu)` of the simply connected subset
  `posPart`, read in the base `boundary_punctured 17` (from `e1bor_mk_eq_classIn`).
  So the transport along `unitPath`, used by `G34RetainedMarkNonchoice.unitMark`, is the flat
  trivialisation `d1_LocalSystem.flatTransport` over `posPart` (`unitPath_flatTransport`).

Both statements are independent of the FM-0 chart ruling. No assembly binder is edited here. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open Set

namespace HodgeLean.Foundations.Program.G34Native.G34PositivePart

open G34RetainedMarkNonchoice
open MarkedReferencePrymEndpoint (boundaryAnchor)

local notation "Win" => (marked_smoothing_domain retainedSmoothingW)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
set_option quotPrecheck false in
local notation "L" => (D).variation.L

/-! ### The positive region -/

/-- The points of the punctured unit polydisc `boundary_punctured 17` whose coordinates all have
positive real part.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 (Dominance and spreading), proof of Theorem
`thm:transfer`, TeX l.369 (transport over a simply connected polydisc; checked against source); the
segment of
`G34RetainedMarkNonchoice.slitSegment` lies in this region. -/
def posPart : Set (boundary_punctured 17) := {b | ∀ j, 0 < (b.val j).re}

example (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) : b ∈ posPart := hb

set_option maxHeartbeats 400000 in
/-- The positive region is open.
Source: continuity of `Complex.re` and of the coordinate projections. -/
theorem posPart_isOpen : IsOpen posPart := by
  have e : posPart = ⋂ j : Fin 17, {b : boundary_punctured 17 | 0 < (b.val j).re} := by
    ext b
    simp only [posPart, mem_ofPred_eq, mem_iInter]
  rw [e]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
    (Complex.continuous_re.comp ((continuous_apply j).comp continuous_subtype_val))

example : IsOpen posPart := posPart_isOpen

set_option maxHeartbeats 400000 in
/-- The image of the positive region in `ℂ¹⁷`.
Source: `posPart`. -/
theorem posPart_image :
    (Subtype.val '' posPart : Set (Fin 17 → ℂ)) =
      {u | u ∈ boundary_punctured 17 ∧ ∀ j, 0 < (u j).re} := by
  ext u
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.2, hb⟩
  · rintro ⟨hu, hre⟩
    exact ⟨⟨u, hu⟩, hre, rfl⟩

set_option maxHeartbeats 400000 in
/-- The image of the positive region in `ℂ¹⁷` is convex.
Source: `G34RetainedMarkNonchoice.segment_mem` (triangle inequality, linearity of `Complex.re`). -/
theorem posPart_image_convex : Convex ℝ (Subtype.val '' posPart : Set (Fin 17 → ℂ)) := by
  rw [posPart_image]
  intro x hx y hy a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  have h := segment_mem hx.1 hy.1 hx.2 hy.2 ⟨b, hb, hb1⟩
  have hab' : a = 1 - b := by linarith
  have e : a • x + b • y = fun j ↦ x j + ((b : ℝ) : ℂ) * (y j - x j) := by
    funext j
    rw [hab']
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  rw [e]
  exact ⟨h.1, h.2⟩

set_option maxHeartbeats 400000 in
/-- The point `(½, …, ½)` lies in the image of the positive region.
Source: `posPart`, `e1_punctured`. -/
theorem half_mem_posPart_image :
    (fun _ : Fin 17 ↦ (1 / 2 : ℂ)) ∈ (Subtype.val '' posPart : Set (Fin 17 → ℂ)) := by
  rw [posPart_image]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · show 0 < ‖(1 / 2 : ℂ)‖ ∧ ‖(1 / 2 : ℂ)‖ < 1
    norm_num
  · norm_num

set_option maxHeartbeats 400000 in
/-- The positive region is simply connected. Source: Hatcher, *Algebraic Topology* (2002), §1.1
(convex sets are contractible; citation not checked against the text); Mathlib
`Convex.contractibleSpace`, `Topology.IsEmbedding.isSimplyConnected_image`. -/
theorem posPart_isSimplyConnected : IsSimplyConnected posPart := by
  apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
  let : ContractibleSpace (Subtype.val '' posPart : Set (Fin 17 → ℂ)) :=
    posPart_image_convex.contractibleSpace ⟨_, half_mem_posPart_image⟩
  exact (inferInstance : SimplyConnectedSpace (Subtype.val '' posPart : Set (Fin 17 → ℂ)))

example : IsSimplyConnected posPart := posPart_isSimplyConnected

/-! ### The segment `unitPath` inside the positive region -/

variable {slitPin : G34SlitComparisonPin}

/-- The reference of the slit datum lies in the positive region.
Source: `MarkedDiagonalIntegralDataOf.reference_pos`. -/
theorem ref_mem_posPart : ref ∈ posPart := (D).reference_pos

example : ref ∈ posPart := ref_mem_posPart

/-- The rescaled point of a retained point of the unit part lies in the positive region.
Source: `G34RetainedMarkNonchoice.unitBase_re_pos`. -/
theorem unitBase_mem_posPart {t : Win} (hu : UnitPart slitPin t) : unitBase hu ∈ posPart :=
  unitBase_re_pos hu

example {t : Win} (hu : UnitPart slitPin t) : unitBase hu ∈ posPart := unitBase_mem_posPart hu

set_option maxHeartbeats 400000 in
/-- The segment `unitPath hu` stays in the positive region.
Source: `G34RetainedMarkNonchoice.segment_mem`. -/
theorem unitPath_mem_posPart {t : Win} (hu : UnitPart slitPin t) (s : unitInterval) :
    unitPath hu s ∈ posPart :=
  (segment_mem ref.2 (unitBase hu).2 (D).reference_pos (unitBase_re_pos hu) s).2

example {t : Win} (hu : UnitPart slitPin t) : unitPath hu 0 ∈ posPart := unitPath_mem_posPart hu 0

set_option maxHeartbeats 400000 in
/-- The class of the segment `unitPath hu` is the class of the simply connected positive region
between the reference and the rescaled point, in the base `boundary_punctured 17`.
Source: `e1bor_mk_eq_classIn` (a path inside a simply connected subset represents `classIn`),
`posPart_isSimplyConnected`, `unitPath_mem_posPart`. -/
theorem unitPath_class_eq_classIn {t : Win} (hu : UnitPart slitPin t) :
    Path.Homotopic.Quotient.mk (unitPath hu) =
      d1_LocalSystem.classIn posPart posPart_isSimplyConnected ⟨ref, ref_mem_posPart⟩
        ⟨unitBase hu, unitBase_mem_posPart hu⟩ :=
  e1bor_mk_eq_classIn posPart posPart_isSimplyConnected ref_mem_posPart
    (unitBase_mem_posPart hu) (unitPath hu) (unitPath_mem_posPart hu)

example {t : Win} (hu : UnitPart slitPin t) :
    Path.Homotopic.Quotient.mk (unitPath hu) =
      d1_LocalSystem.classIn posPart posPart_isSimplyConnected ⟨ref, ref_mem_posPart⟩
        ⟨unitBase hu, unitBase_mem_posPart hu⟩ :=
  unitPath_class_eq_classIn hu

set_option maxHeartbeats 400000 in
/-- The complexified transport along `unitPath hu` is the flat trivialisation over the positive
region from the reference to the rescaled point.
Source: `unitPath_class_eq_classIn`, `d1_LocalSystem.flatTransport`. -/
theorem unitPath_flatTransport {t : Win} (hu : UnitPart slitPin t) :
    (L).flatTransport posPart posPart_isSimplyConnected ⟨ref, ref_mem_posPart⟩
        ⟨unitBase hu, unitBase_mem_posPart hu⟩ =
      LinearEquiv.baseChange ℚ ℂ _ _ ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))) := by
  rw [unitPath_class_eq_classIn hu]
  rfl

example {t : Win} (hu : UnitPart slitPin t) :
    (L).flatTransport posPart posPart_isSimplyConnected ⟨ref, ref_mem_posPart⟩
        ⟨unitBase hu, unitBase_mem_posPart hu⟩ =
      LinearEquiv.baseChange ℚ ℂ _ _ ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))) :=
  unitPath_flatTransport hu

end HodgeLean.Foundations.Program.G34Native.G34PositivePart
