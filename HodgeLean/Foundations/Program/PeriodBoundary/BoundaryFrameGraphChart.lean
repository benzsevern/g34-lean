module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryGraphChartAnalytic

@[expose] public section

/-!
# Analytic paper-chart coordinate of an analytic frame (S2 unit U5b)

A family of frames `w i s ∈ Block × Block` (`Block := Fin 4 → ℂ`), analytic on an open set,
linearly independent at `x₀`, and spanning a plane transversal to the first block
`range inl` at `x₀`, has near `x₀` an analytic paper-chart coordinate `Y s`: the span of the
frame is the graph `{(Y s y, y)}` over the second block (the plane `paperGraph (toLin' (Y s))`
of `G34PlaneAmendmentJointWitness`, written out as `range ((toLin' (Y s)).prod id)` so that this
file does not import the G34 assembly).

Route: the second-block matrix `B` of the frame is invertible at `x₀` (a kernel vector of `B`
gives a frame combination in `range inl`, which transversality and linear independence force
to vanish); `det B ≠ 0` is open; `Y := A * B⁻¹` with `A` the first-block matrix is analytic by
`boundary_graph_chart_analytic`; and the column span of `(A, B)` is the graph of `A * B⁻¹`.
-/

noncomputable section
open Filter Topology
open scoped Matrix

namespace HodgeLean.Foundations.Program

namespace BoundaryFrameGraphChart

variable {n : ℕ}

/-- First-block matrix of a frame: column `i` is the first component of `v i`.
Source: Griffiths--Harris, Principles of Algebraic Geometry (1978), ch. 1, §5, the block matrix
of a frame in an affine Grassmannian chart (citation not checked against the text). -/
def firstBlock (v : Fin n → (Fin n → ℂ) × (Fin n → ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k i ↦ (v i).1 k

/-- Second-block matrix of a frame: column `i` is the second component of `v i`.
Source: Griffiths--Harris, Principles of Algebraic Geometry (1978), ch. 1, §5, the block matrix
of a frame in an affine Grassmannian chart (citation not checked against the text). -/
def secondBlock (v : Fin n → (Fin n → ℂ) × (Fin n → ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k i ↦ (v i).2 k

/-- The coefficient map of a frame is the pair of its block matrices.
Source: definition of `Fintype.linearCombination` and `Matrix.mulVec`. -/
theorem linearCombination_eq_prod (v : Fin n → (Fin n → ℂ) × (Fin n → ℂ)) :
    Fintype.linearCombination ℂ v =
      (Matrix.toLin' (firstBlock v)).prod (Matrix.toLin' (secondBlock v)) := by
  apply LinearMap.ext
  intro c
  rw [Fintype.linearCombination_apply]
  refine Prod.ext ?_ ?_
  · show (∑ i, c i • v i).1 = firstBlock v *ᵥ c
    funext k
    simp [firstBlock, Matrix.mulVec, dotProduct, Prod.fst_sum, Finset.sum_apply, mul_comm]
  · show (∑ i, c i • v i).2 = secondBlock v *ᵥ c
    funext k
    simp [secondBlock, Matrix.mulVec, dotProduct, Prod.snd_sum, Finset.sum_apply, mul_comm]

/-- The span of a frame is the column space of its pair of block matrices.
Source: `Fintype.range_linearCombination`. -/
theorem span_range_eq_range_prod (v : Fin n → (Fin n → ℂ) × (Fin n → ℂ)) :
    Submodule.span ℂ (Set.range v) =
      LinearMap.range ((Matrix.toLin' (firstBlock v)).prod (Matrix.toLin' (secondBlock v))) := by
  rw [← Fintype.range_linearCombination, linearCombination_eq_prod]

/-- Where the second block `B` is invertible, the column space of `(A, B)` is the paper-chart
graph `{(A B⁻¹ y, y)}`.
Source: Griffiths--Harris, Principles of Algebraic Geometry (1978), ch. 1, §5, affine
Grassmannian charts (citation not checked against the text). -/
theorem range_prod_eq_graph (A B : Matrix (Fin n) (Fin n) ℂ) (hB : IsUnit B.det) :
    LinearMap.range ((Matrix.toLin' A).prod (Matrix.toLin' B)) =
      LinearMap.range ((Matrix.toLin' (A * B⁻¹)).prod LinearMap.id) := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨v, hv⟩
    have hv1 : A *ᵥ v = a := congrArg Prod.fst hv
    have hv2 : B *ᵥ v = b := congrArg Prod.snd hv
    refine ⟨b, Prod.ext ?_ rfl⟩
    show (A * B⁻¹) *ᵥ b = a
    rw [← hv1, ← hv2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right _ _ hB]
  · rintro ⟨y, hy⟩
    have hy1 : (A * B⁻¹) *ᵥ y = a := congrArg Prod.fst hy
    have hy2 : y = b := congrArg Prod.snd hy
    refine ⟨B⁻¹ *ᵥ y, Prod.ext ?_ ?_⟩
    · show A *ᵥ (B⁻¹ *ᵥ y) = a
      rw [Matrix.mulVec_mulVec, hy1]
    · show B *ᵥ (B⁻¹ *ᵥ y) = b
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec, hy2]

/-- A linearly independent frame whose span is transversal to the first block has an invertible
second-block matrix.
Source: rank–nullity (`Matrix.exists_mulVec_eq_zero_iff`). -/
theorem secondBlock_det_ne_zero (v : Fin n → (Fin n → ℂ) × (Fin n → ℂ))
    (hli : LinearIndependent ℂ v)
    (htr : Disjoint (Submodule.span ℂ (Set.range v))
      (LinearMap.range (LinearMap.inl ℂ (Fin n → ℂ) (Fin n → ℂ)))) :
    (secondBlock v).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hBc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hmem : Fintype.linearCombination ℂ v c ∈ Submodule.span ℂ (Set.range v) := by
    rw [← Fintype.range_linearCombination]
    exact LinearMap.mem_range_self _ c
  have hinl : Fintype.linearCombination ℂ v c ∈
      LinearMap.range (LinearMap.inl ℂ (Fin n → ℂ) (Fin n → ℂ)) := by
    refine ⟨firstBlock v *ᵥ c, ?_⟩
    rw [linearCombination_eq_prod]
    refine Prod.ext rfl ?_
    show (0 : Fin n → ℂ) = secondBlock v *ᵥ c
    rw [hBc]
  have hzero := Submodule.disjoint_def.1 htr _ hmem hinl
  rw [Fintype.linearCombination_apply] at hzero
  exact hc (funext (Fintype.linearIndependent_iff.1 hli c hzero))

end BoundaryFrameGraphChart

open BoundaryFrameGraphChart in
/-- **Analytic paper-chart coordinate from analytic frames (S2 unit U5b).** Frames `w i s`
analytic on an open `U ∋ x₀`, linearly independent at `x₀` and spanning a plane transversal to
the first block at `x₀`, have an entrywise analytic coordinate `Y` at `x₀` with
`span (w s) = range ((toLin' (Y s)).prod id)` (the paper-chart plane of `Y s`) near `x₀`.
Source: Griffiths--Harris, Principles of Algebraic Geometry (1978), ch. 1, §5, affine
Grassmannian charts (citation not checked against the text). -/
theorem paperGraph_coord_analytic_of_frames {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F]
    (w : Fin 4 → F → (Fin 4 → ℂ) × (Fin 4 → ℂ)) (U : Set F) (hU : IsOpen U) (x₀ : F)
    (hx₀ : x₀ ∈ U)
    (hw : ∀ i k, AnalyticOnNhd ℂ (fun s ↦ (w i s).1 k) U ∧
      AnalyticOnNhd ℂ (fun s ↦ (w i s).2 k) U)
    (hli : LinearIndependent ℂ (fun i ↦ w i x₀))
    (htr : Disjoint (Submodule.span ℂ (Set.range fun i ↦ w i x₀))
      (LinearMap.range (LinearMap.inl ℂ (Fin 4 → ℂ) (Fin 4 → ℂ)))) :
    ∃ Y : F → Matrix (Fin 4) (Fin 4) ℂ, (∀ k l, AnalyticAt ℂ (fun s ↦ Y s k l) x₀) ∧
      ∀ᶠ s in 𝓝 x₀, Submodule.span ℂ (Set.range fun i ↦ w i s) =
        LinearMap.range ((Matrix.toLin' (Y s)).prod LinearMap.id) := by
  have hA : ∀ k i, AnalyticOnNhd ℂ (fun s ↦ firstBlock (fun j ↦ w j s) k i) U :=
    fun k i ↦ (hw i k).1
  have hB : ∀ k i, AnalyticOnNhd ℂ (fun s ↦ secondBlock (fun j ↦ w j s) k i) U :=
    fun k i ↦ (hw i k).2
  have hcont : ContinuousOn (fun s ↦ (secondBlock (fun j ↦ w j s)).det) U :=
    (HodgeLean.Foundations.b63r_mat_det_analytic _ hB).continuousOn
  have hV : IsOpen (U ∩ (fun s ↦ (secondBlock (fun j ↦ w j s)).det) ⁻¹' {0}ᶜ) :=
    hcont.isOpen_inter_preimage hU isOpen_compl_singleton
  have hx₀V : x₀ ∈ U ∩ (fun s ↦ (secondBlock (fun j ↦ w j s)).det) ⁻¹' {0}ᶜ :=
    ⟨hx₀, secondBlock_det_ne_zero _ hli htr⟩
  refine ⟨fun s ↦ firstBlock (fun j ↦ w j s) * (secondBlock (fun j ↦ w j s))⁻¹,
    fun k l ↦ ?_, ?_⟩
  · exact boundary_graph_chart_analytic (fun s ↦ secondBlock (fun j ↦ w j s))
      (fun s ↦ firstBlock (fun j ↦ w j s)) _
      (fun i j ↦ (hB i j).mono Set.inter_subset_left)
      (fun i j ↦ (hA i j).mono Set.inter_subset_left)
      (fun s hs ↦ hs.2) k l x₀ hx₀V
  · filter_upwards [hV.mem_nhds hx₀V] with s hs
    rw [span_range_eq_range_prod, range_prod_eq_graph _ _ (isUnit_iff_ne_zero.2 hs.2)]

#print axioms paperGraph_coord_analytic_of_frames

end HodgeLean.Foundations.Program
