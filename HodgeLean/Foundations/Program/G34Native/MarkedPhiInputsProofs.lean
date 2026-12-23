module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilGraphPeriodFields
public import HodgeLean.Foundations.Program.UniversalFamilyCoverDefs

@[expose] public section

noncomputable section
open scoped BigOperators Matrix TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

theorem weil_graph_frame_blocks_of_range_aux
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
      (∀ t ∈ V, tail t = A t * head t) := by
  let head (t : E) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => (frame t (Pi.single j 1)).1 i
  let tail (t : E) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => (frame t (Pi.single j 1)).2 i
  refine ⟨head, tail, rfl, rfl, fun i j => (han j i).1, fun i j => (han j i).2, ?_, ?_⟩
  · intro t ht
    let front := (LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).comp (frame t)
    have hmatrix : head t = LinearMap.toMatrix' front := by
      ext i j
      rw [LinearMap.toMatrix'_apply]
      rfl
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro y
    have hy : (y, Matrix.toLin' (A t) y) ∈ LinearMap.range (frame t) := by
      rw [hrange ⟨t, ht⟩, hgraph ⟨t, ht⟩]
      exact (LinearMap.mem_graph_iff _ _).mpr rfl
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    rw [hmatrix, LinearMap.toMatrix'_mulVec]
    exact congrArg Prod.fst hx
  · intro t ht
    ext i j
    have hcolumn : frame t (Pi.single j 1) ∈ (Matrix.toLin' (A t)).graph := by
      rw [← hgraph ⟨t, ht⟩, ← hrange ⟨t, ht⟩]
      exact ⟨Pi.single j 1, rfl⟩
    have htail := (LinearMap.mem_graph_iff _ _).mp hcolumn
    exact congrFun htail i

theorem weil_positive_plane_of_polarization_aux
    {n : ℕ} (P : wtr_Variety n) (hP : wtr_PolarizedWeil n P)
    (mark : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] (ℂ ⊗[ℚ] HQ P.X 1))
    (hinj : Function.Injective mark)
    (hsplit : ∀ v, (Complex.I * ((polarizationForm (torusCohomology_cupProductOf P.X)
      hP.nondegenerate).baseChange ℂ (mark v) (HodgeBlocks.sigmaQ _ (mark v)))).re =
        (∑ i, Complex.normSq (v.1 i)) - ∑ i, Complex.normSq (v.2 i)) :
    ∀ v ∈ (b60c_F P).comap mark, v ≠ 0 →
      ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i) := by
  intro v hv hv0
  obtain ⟨pol, hpol⟩ := hP.positive
  have hne : mark v ≠ 0 := by
    simpa only [map_zero] using hinj.ne hv0
  have hp := pol.positive 1 0 (by norm_num) (mark v) (Submodule.mem_comap.mp hv) hne
  rw [hpol] at hp
  exact sub_pos.mp (by
    simpa only [HodgeBlocks.Iexp, sub_zero, zpow_one, hsplit v] using hp)

theorem boundary_finrank_of_graph_comap_aux
    {K E P Q : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup P] [Module K P]
    [AddCommGroup Q] [Module K Q]
    (F₀ : Submodule K E) (coords : E ≃ₗ[K] P × Q) (A : P →ₗ[K] Q)
    (hgraph : F₀ = A.graph.comap coords.toLinearMap) :
    Module.finrank K F₀ = Module.finrank K P := by
  let graphMap := coords.symm.toLinearMap ∘ₗ (LinearMap.id.prod A)
  have hinj : Function.Injective graphMap := coords.symm.injective.comp
    (fun _ _ h => congrArg Prod.fst h)
  have hrange : F₀ = LinearMap.range graphMap := by
    rw [hgraph]
    ext x
    constructor
    · intro hx
      have h := (LinearMap.mem_graph_iff A (coords x)).mp hx
      refine ⟨(coords x).1, ?_⟩
      change coords.symm ((coords x).1, A (coords x).1) = x
      rw [← h]
      exact coords.symm_apply_apply x
    · rintro ⟨v, rfl⟩
      apply (LinearMap.mem_graph_iff A (coords (graphMap v))).mpr
      change (coords (coords.symm (v, A v))).2 = A (coords (coords.symm (v, A v))).1
      rw [coords.apply_symm_apply]
  rw [hrange, LinearMap.finrank_range_of_inj hinj]

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``weil_graph_frame_blocks_of_range_aux,
      ``weil_positive_plane_of_polarization_aux, ``boundary_finrank_of_graph_comap_aux] do
    for dependency in ← collectAxioms theoremName do
      unless allowed.contains dependency do
        throwError "{theoremName}: forbidden dependency {dependency}"

end HodgeLean.Foundations.Program
