module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootLimitProjectors
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCommonExtension
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPrincipalLift
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPrescribedHeadReductionDefs
import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
open HodgeLean.Papers
open scoped UpperHalfPlane TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrame

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "Split" => (Block × Block)
local notation "root" => (hp_embed QuadraticAlgebra.omega)

variable {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
  (D : MarkedDiagonalIntegralData W s)

local notation "zRef" => (fun _ : Fin 17 ↦ D.reference)
local notation "Ref" => (D.variation.L.cFiber (boundary_cover 17 zRef))
local notation "A" => (marked_diagonal_operator D : Module.End ℂ Ref)
local notation "Cols" => (Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 zRef))))

/-- Rescale marked chart coordinates to the common VHS.
Source: `MarkedDiagonalIntegralDataOf.chart_mem`. -/
def pullback (t : Base) : Base := fun j ↦ t j / (D.radius : ℂ)

example : pullback D 0 = 0 := by
  funext j
  exact zero_div _

/-- The common plane on the principal lift of the rescaled slit.
Source: `boundary_descendedUntwist_cover` and `boundary_cover_principalLift`. -/
def plane (t : Base) (ht : pullback D t ∈ boundary_punctured 17) : Submodule ℂ Ref :=
  boundary_untwisted D.variation zRef (boundary_principalLift ⟨_, ht⟩) 1

example (t : Base) (ht : pullback D t ∈ boundary_punctured 17) : 0 ∈ plane D t ht :=
  (plane D t ht).zero_mem

/-- The full-slit extension condition on a single collection of common VHS columns.
Source: `boundary_common_extension_aux`, with coverage of the rescaled slit explicit. -/
def HasColumns : Prop :=
  ∃ U : TopologicalSpace.Opens Base, (0 : Base) ∈ U ∧
    (∀ t : marked_smoothing_domain W, pullback D t.val ∈ U) ∧
    ∃ σ : Cols → Base → Ref,
      (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) U) ∧
      (∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
      (∀ z, (boundary_cover 17 z).val ∈ U →
        Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover 17 z).val) =
          boundary_untwisted D.variation zRef z 1)

example (h : HasColumns D) : ∃ U : TopologicalSpace.Opens Base,
    (0 : Base) ∈ U ∧ ∀ t : marked_smoothing_domain W, pullback D t.val ∈ U :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩

/-- Synthesize a vector from the single choice of analytic columns on the rescaled chart.
Source: `boundary_common_extension_aux` and finite linear combination of its columns. -/
def synthesis (h : HasColumns D) (t : Base) : (Cols → ℂ) →ₗ[ℂ] Ref :=
  ∑ i : Cols, (LinearMap.proj i : (Cols → ℂ) →ₗ[ℂ] ℂ).smulRight
    (h.choose_spec.2.2.choose i (pullback D t))

example (h : HasColumns D) (t : Base) : synthesis D h t 0 = 0 := map_zero _

/-- The signed polynomial projector lands in the corresponding reference eigenspace.
Source: `marked_root_reference_quadratic` and `marked_root_limit_projector`. -/
theorem projector_mem (left : Bool) (x : Ref) :
    marked_root_limit_projector D (if left then root else -root) x ∈
      Module.End.eigenspace A (if left then root else -root) := by
  let op : Module.End ℂ Ref := marked_diagonal_operator D
  let a : ℂ := root
  have h : op (op x - (-a) • x) = a • (op x - (-a) • x) :=
    marked_root_reference_quadratic D hp_embed x
  have hneg : op (op x - a • x) = (-a) • (op x - a • x) := by
    calc
      op (op x - a • x) = op (op x - (-a) • x) + ((-a) - a) • op x := by
        simp only [map_sub, map_smul]
        module
      _ = (-a) • (op x - a • x) := by rw [h]; module
  let b : ℂ := if left then a else -a
  let y : Ref := (b - (-b))⁻¹ • (op x - (-b) • x)
  have hy : op y = b • y := by
    have hb : op (op x - (-b) • x) = b • (op x - (-b) • x) := by
      cases left
      · simpa only [b, Bool.false_eq_true, if_false, neg_neg] using hneg
      · exact h
    change op ((b - (-b))⁻¹ • (op x - (-b) • x)) = b • y
    rw [map_smul, hb]
    exact smul_comm _ _ _
  have hmem : y ∈ op.eigenspace b := Module.End.mem_eigenspace_iff.mpr hy
  exact hmem

/-- The prescribed coordinates of the signed reference eigenspace.
Source: `marked_root_limit_left_mark`, `marked_root_limit_right_mark` and `marked_root_limit_chart`. -/
def mark (left : Bool) : Split ≃ₗ[ℂ] Module.End.eigenspace A (if left then root else -root) := by
  cases left
  · exact (marked_root_limit_chart false).symm.trans (marked_root_limit_right_mark D)
  · exact (marked_root_limit_chart true).symm.trans (marked_root_limit_left_mark D)

example (left : Bool) : mark D left 0 = 0 := map_zero _

/-- Project the same analytic source in both reference eigenspaces before taking chart coordinates.
Source: `marked_root_limit_projector` and `marked_root_limit_chart`. -/
def projected (h : HasColumns D) (left : Bool) (t : Base) : (Cols → ℂ) →L[ℂ] Split :=
  (((mark D left).symm.toLinearMap ∘ₗ
    (marked_root_limit_projector D (if left then root else -root)).codRestrict _
      (projector_mem D left)) ∘ₗ synthesis D h t).toContinuousLinearMap

example (h : HasColumns D) (left : Bool) (t : Base) : projected D h left t 0 = 0 :=
  map_zero _

/-- The prescribed head of a projected frame.
Source: the first component in `boundary_reduceFrameAt`. -/
def head {C : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    (f : C →L[ℂ] Split) : C →L[ℂ] Block :=
  (ContinuousLinearMap.fst ℂ Block Block).comp f

example {C : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    (f : C →L[ℂ] Split) : head f 0 = 0 := map_zero _

/-- Embed the fixed chart coordinates in the reference fibre.
Source: `marked_root_limit_chart` and `marked_diagonal_reference_eigenmarkings`. -/
def embed (left : Bool) : Split →ₗ[ℂ] Ref :=
  (Module.End.eigenspace A (if left then root else -root)).subtype ∘ₗ (mark D left).toLinearMap

example (left : Bool) : embed D left 0 = 0 := map_zero _

end HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrame
