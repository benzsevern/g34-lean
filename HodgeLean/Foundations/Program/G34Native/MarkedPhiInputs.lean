module

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiInputsProofs

/-! Implications from a holomorphic spanning frame, a split polarization comparison, and a graph
identification at the limit, respectively. The construction of these geometric data on the marked
chart is not proved in this file. -/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

/-- Take the head and tail entries of a holomorphic frame spanning the given graph.
Source: Griffiths–Harris, Principles of Algebraic Geometry, Ch. 1, §5;
`boundary_frame_head_unit_of_range`. -/
theorem weil_graph_frame_blocks_of_range
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (V : Set E) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (plane : V → Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)))
    (frame : E → (Fin n → ℂ) →ₗ[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)))
    (han : ∀ j i, AnalyticOnNhd ℂ (fun t => (frame t (Pi.single j 1)).1 i) V ∧
      AnalyticOnNhd ℂ (fun t => (frame t (Pi.single j 1)).2 i) V)
    (hrange : ∀ t : V, LinearMap.range (frame t) = plane t)
    (hgraph : ∀ t : V, plane t = (Matrix.toLin' (A t)).graph) :
    ∃ head tail : E → Matrix (Fin n) (Fin n) ℂ,
      head = (fun t => Matrix.of fun i j => (frame t (Pi.single j 1)).1 i) ∧
      tail = (fun t => Matrix.of fun i j => (frame t (Pi.single j 1)).2 i) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun t => head t i j) V) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun t => tail t i j) V) ∧
      (∀ t ∈ V, IsUnit (head t)) ∧
      (∀ t ∈ V, tail t = A t * head t) :=
  weil_graph_frame_blocks_of_range_aux V A plane frame han hrange hgraph

example
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (V : Set E) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (plane : V → Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)))
    (frame : E → (Fin n → ℂ) →ₗ[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)))
    (han : ∀ j i, AnalyticOnNhd ℂ (fun t => (frame t (Pi.single j 1)).1 i) V ∧
      AnalyticOnNhd ℂ (fun t => (frame t (Pi.single j 1)).2 i) V)
    (hrange : ∀ t : V, LinearMap.range (frame t) = plane t)
    (hgraph : ∀ t : V, plane t = (Matrix.toLin' (A t)).graph) :
    ∃ head tail : E → Matrix (Fin n) (Fin n) ℂ,
      head = (fun t => Matrix.of fun i j => (frame t (Pi.single j 1)).1 i) ∧
      tail = (fun t => Matrix.of fun i j => (frame t (Pi.single j 1)).2 i) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun t => head t i j) V) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun t => tail t i j) V) ∧
      (∀ t ∈ V, IsUnit (head t)) ∧
      (∀ t ∈ V, tail t = A t * head t) :=
  weil_graph_frame_blocks_of_range V A plane frame han hrange hgraph

/-- Transfer Hodge–Riemann positivity to a split coordinate marking of a Weil fibre.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§4.1–4.2;
`wtr_PolarizedWeil.positive` and `b60c_member_riemann_pullback`. -/
theorem weil_positive_plane_of_polarization
    {n : ℕ} (P : wtr_Variety n) (hP : wtr_PolarizedWeil n P)
    (mark : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] (ℂ ⊗[ℚ] HQ P.X 1))
    (hinj : Function.Injective mark)
    (hsplit : ∀ v, (Complex.I * ((polarizationForm (torusCohomology_cupProductOf P.X)
      hP.nondegenerate).baseChange ℂ (mark v) (HodgeBlocks.sigmaQ _ (mark v)))).re =
        (∑ i, Complex.normSq (v.1 i)) - ∑ i, Complex.normSq (v.2 i)) :
    ∀ v ∈ (b60c_F P).comap mark, v ≠ 0 →
      ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i) :=
  weil_positive_plane_of_polarization_aux P hP mark hinj hsplit

example
    {n : ℕ} (P : wtr_Variety n) (hP : wtr_PolarizedWeil n P)
    (mark : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] (ℂ ⊗[ℚ] HQ P.X 1))
    (hinj : Function.Injective mark)
    (hsplit : ∀ v, (Complex.I * ((polarizationForm (torusCohomology_cupProductOf P.X)
      hP.nondegenerate).baseChange ℂ (mark v) (HodgeBlocks.sigmaQ _ (mark v)))).re =
        (∑ i, Complex.normSq (v.1 i)) - ∑ i, Complex.normSq (v.2 i)) :
    ∀ v ∈ (b60c_F P).comap mark, v ≠ 0 →
      ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i) :=
  weil_positive_plane_of_polarization P hP mark hinj hsplit

/-- A plane identified with a graph has the dimension of the source of that graph.
Source: G34 v1.5, Lemma 8.3 and proof of Proposition 8.5;
the graph projection used in `marked_smoothing_diagonal_limit_plane`. -/
theorem boundary_finrank_of_graph_comap
    {K E P Q : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup P] [Module K P]
    [AddCommGroup Q] [Module K Q]
    (F₀ : Submodule K E) (coords : E ≃ₗ[K] P × Q) (A : P →ₗ[K] Q)
    (hgraph : F₀ = A.graph.comap coords.toLinearMap) :
    Module.finrank K F₀ = Module.finrank K P :=
  boundary_finrank_of_graph_comap_aux F₀ coords A hgraph

example
    {K E P Q : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup P] [Module K P]
    [AddCommGroup Q] [Module K Q]
    (F₀ : Submodule K E) (coords : E ≃ₗ[K] P × Q) (A : P →ₗ[K] Q)
    (hgraph : F₀ = A.graph.comap coords.toLinearMap) :
    Module.finrank K F₀ = Module.finrank K P :=
  boundary_finrank_of_graph_comap F₀ coords A hgraph

end HodgeLean.Foundations.Program
