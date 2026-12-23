module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryFrameGraph
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPeriodGraphCoordinates
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousLog

@[expose] public section

noncomputable section
open HodgeLean.Papers
open Filter Topology
open scoped BigOperators Matrix UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

theorem boundary_local_bounded_period_of_frame_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (a : E) (W : TopologicalSpace.Opens E) (ha : a ∈ W)
    (frame : E → (Fin n → ℂ) →L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)))
    (hframe : AnalyticOnNhd ℂ frame W)
    (hunit : IsUnit ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).comp (frame a))) :
    ∃ U : TopologicalSpace.Opens E, a ∈ U ∧ U ≤ W ∧
      ∃ (ψ : E → Fin (n ^ 2) → ℂ) (C : ℝ),
        AnalyticOnNhd ℂ ψ U ∧ (∀ t ∈ U, ‖ψ t‖ ≤ C) ∧
        ∀ t ∈ U, LinearMap.range (frame t).toLinearMap =
          (Matrix.toLin' (wtr_toMat n (ψ t))).graph := by
  let P := Fin n → ℂ
  let head := ContinuousLinearMap.fst ℂ P P
  let tail := ContinuousLinearMap.snd ℂ P P
  let ψ : E → Fin (n ^ 2) → ℂ := fun t ↦
    (boundary_periodHomEquiv n).symm (boundary_frameGraph head tail (frame t))
  have hψAt (t : E) (ht : t ∈ W) (hu : IsUnit (head.comp (frame t))) :
      AnalyticAt ℂ ψ t :=
    ((boundary_periodHomEquiv n).symm.toContinuousLinearMap.analyticAt _).comp
      (boundary_frameGraph_analytic head tail (hframe t ht) hu)
  have hhead : ContinuousAt (fun t ↦ head.comp (frame t)) a :=
    continuousAt_const.clm_comp (hframe a ha).continuousAt
  have hunitNear : ∀ᶠ t in 𝓝 a, IsUnit (head.comp (frame t)) :=
    hhead.eventually (Units.isOpen.mem_nhds hunit)
  have hlt : ‖ψ a‖ < ‖ψ a‖ + 1 := lt_add_one _
  have hbound : ∀ᶠ t in 𝓝 a, ‖ψ t‖ < ‖ψ a‖ + 1 :=
    (hψAt a ha hunit).continuousAt.norm.eventually_lt continuousAt_const hlt
  have hW : ∀ᶠ t in 𝓝 a, t ∈ W := W.isOpen.mem_nhds ha
  obtain ⟨U, hsub, hopen, haU⟩ := mem_nhds_iff.mp (hW.and (hunitNear.and hbound))
  refine ⟨⟨U, hopen⟩, haU, fun t ht ↦ (hsub ht).1, ψ, ‖ψ a‖ + 1, ?_, ?_, ?_⟩
  · intro t ht
    exact hψAt t (hsub ht).1 (hsub ht).2.1
  · intro t ht
    exact ((hsub ht).2.2).le
  · intro t ht
    have hu := (hsub ht).2.1
    have hnormal := boundary_frameGraph_normalized head tail (frame t) hu
    have hprod : head.prod tail = ContinuousLinearMap.id ℂ (P × P) := by
      ext x <;> rfl
    rw [hprod, ContinuousLinearMap.id_comp] at hnormal
    have hcoord : boundary_periodHomEquiv n (ψ t) =
        boundary_frameGraph head tail (frame t) :=
      (boundary_periodHomEquiv n).apply_symm_apply _
    rw [← boundary_frame_normalization_range head (frame t) hu, hnormal, ← hcoord]
    let L := Matrix.toLin' (wtr_toMat n (ψ t))
    change LinearMap.range (boundary_graphInclusion (boundary_periodHomEquiv n (ψ t))).toLinearMap =
      L.graph
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact (LinearMap.mem_graph_iff L _).2 rfl
    · intro x hx
      refine ⟨x.1, Prod.ext rfl ?_⟩
      exact ((LinearMap.mem_graph_iff L x).1 hx).symm

theorem boundary_untwisted_inf_eigenspace_of_flat_aux
    {n : ℕ} (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (p : ℤ) (z₀ z : Fin n → ℍ) (a : ℂ) :
    boundary_untwisted V z₀ z p ⊓ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a =
      (boundary_lifted V z₀ z p ⊓ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a).map
        (e1_expNil (∑ j, (z j : ℂ) •
          (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ)) := by
  let T (j : Fin n) := (boundary_monodromy V z₀ j).toLinearMap
  let A := J (boundary_cover n z₀)
  have commute_log {X Y : Module.End ℚ (V.L.fiber (boundary_cover n z₀))}
      (h : Commute X Y) : Commute X (e1_monodromyLog Y) := by
    unfold e1_monodromyLog
    split
    · apply Commute.smul_right
      unfold e1_logUnipotent
      apply Commute.sum_right
      intro k _
      apply Commute.smul_right
      exact ((h.pow_right _).sub_right (Commute.one_right X)).pow_right _
    · exact Commute.zero_right X
  let B := A.baseChange ℂ
  let M (j : Fin n) := (z j : ℂ) • (e1_monodromyLog (T j)).baseChange ℂ
  let N := ∑ j, M j
  have hnil : IsNilpotent N := by
    apply Commute.isNilpotent_sum
    · intro j _
      exact ((e1_monodromyLog_isNilpotent (T j)).map
        (Module.End.baseChangeHom ℚ ℂ _)).smul (z j : ℂ)
    · intro i j _ _
      have h := commute_log (commute_log (boundary_actual_monodromy_commute V z₀ i j)).symm
      exact ((h.symm.map (Module.End.baseChangeHom ℚ ℂ _)).smul_left
        (z i : ℂ)).smul_right (z j : ℂ)
  have hNB : Commute N B := by
    apply Commute.sum_left
    intro j _
    have hT : Commute A (T j) := by
      rw [commute_iff_eq]
      apply LinearMap.ext
      intro y
      exact (hJ (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)) y).symm
    exact (((commute_log hT).symm).map
      (Module.End.baseChangeHom ℚ ℂ _)).smul_left (z j : ℂ)
  let F := e1_expNil N
  have hinj : Function.Injective F := by
    have hleft : Function.LeftInverse (e1_expNil (-N)) F := by
      intro x
      change (e1_expNil (-N) * e1_expNil N) x = x
      rw [PeriodDomainGeometryGeo_expNil_neg_mul hnil]
      rfl
    exact hleft.injective
  have hcomm (x : V.L.cFiber (boundary_cover n z₀)) : F (B x) = B (F x) :=
    LinearMap.congr_fun (LimitMixedHodgeTop2.commute_expNil hNB).eq x
  let P := boundary_lifted V z₀ z p
  change P.map F ⊓ Module.End.eigenspace B a = (P ⊓ Module.End.eigenspace B a).map F
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx.1
    have heig := Module.End.mem_eigenspace_iff.mp hx.2
    refine Submodule.mem_map.mpr ⟨y, ⟨hy, Module.End.mem_eigenspace_iff.mpr ?_⟩, rfl⟩
    apply hinj
    rw [hcomm, map_smul]
    exact heig
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    refine ⟨Submodule.mem_map.mpr ⟨y, hy.1, rfl⟩, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [← hcomm, Module.End.mem_eigenspace_iff.mp hy.2, map_smul]

#print axioms boundary_local_bounded_period_of_frame_aux
#print axioms boundary_untwisted_inf_eigenspace_of_flat_aux

end HodgeLean.Foundations.Program
