module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedSlitFrame

@[expose] public section

noncomputable section
open scoped BigOperators Matrix
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

theorem marked_left_frame_range_of_columns_aux
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (a : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) a))
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (e : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (frame : (Fin 17 → ℂ) → (Fin 4 → ℂ) →L[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (hperiod : ∀ t : marked_smoothing_domain W,
      marked_smoothing_plane (s t) a (mark t) =
        (Matrix.toLin' (wtr_toMat 4 (period t))).graph)
    (hhead : ∀ t : marked_smoothing_domain W,
      IsUnit ((ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → ℂ)).comp (frame t)))
    (hcols : ∀ (t : marked_smoothing_domain W) (j : Fin 4),
      frame t (Pi.single j 1) ∈ (marked_smoothing_plane (s t) a (mark t)).map
        (e.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap)) :
    ∀ t : marked_smoothing_domain W,
      (marked_smoothing_plane (s t) a (mark t)).map
        (e.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap) =
        LinearMap.range (frame t).toLinearMap := by
  intro t
  let untwist := e.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap
  let plane := (marked_smoothing_plane (s t) a (mark t)).map untwist
  let f := (frame t).toLinearMap
  change plane = LinearMap.range f
  have hle : LinearMap.range f ≤ plane := by
    rintro _ ⟨v, rfl⟩
    let b := Pi.basisFun ℂ (Fin 4)
    have hsum : (∑ j, f (b.repr v j • b j)) ∈ plane := by
      refine plane.sum_mem fun j _ => ?_
      rw [map_smul]
      apply plane.smul_mem
      change f (Pi.basisFun ℂ (Fin 4) j) ∈ plane
      rw [Pi.basisFun_apply]
      exact hcols t j
    rw [← map_sum, b.sum_repr] at hsum
    exact hsum
  have hinj : Function.Injective f := by
    intro x y hxy
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp (hhead t)).1
    exact congrArg Prod.fst hxy
  let periodMap := Matrix.toLin' (wtr_toMat 4 (period t))
  let graphMap := (LinearMap.id : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)).prod periodMap
  have hgraph : periodMap.graph = LinearMap.range graphMap := by
    ext x
    constructor
    · intro hx
      exact ⟨x.1, Prod.ext rfl ((LinearMap.mem_graph_iff periodMap x).mp hx).symm⟩
    · rintro ⟨v, rfl⟩
      exact (LinearMap.mem_graph_iff periodMap (graphMap v)).mpr rfl
  symm
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [LinearMap.finrank_range_of_inj hinj]
  change Module.finrank ℂ ((marked_smoothing_plane (s t) a (mark t)).map untwist) ≤ _
  rw [hperiod t]
  change Module.finrank ℂ (periodMap.graph.map untwist) ≤ _
  calc
    _ ≤ Module.finrank ℂ periodMap.graph := Submodule.finrank_map_le _ _
    _ = Module.finrank ℂ (Fin 4 → ℂ) := by
      rw [hgraph, LinearMap.finrank_range_of_inj (fun _ _ h => congrArg Prod.fst h)]

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for dependency in ← collectAxioms ``marked_left_frame_range_of_columns_aux do
    unless allowed.contains dependency do
      throwError "marked_left_frame_range_of_columns_aux: forbidden dependency {dependency}"

end HodgeLean.Foundations.Program.G34Native
