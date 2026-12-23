module

public import HodgeLean.Foundations.Program.LimitMixedHodge

@[expose] public section

/-!
# Frames for a common boundary filtration

These are frame and limit adapters for unit B. They do not construct the
several-variable holomorphic extension of an untwisted period map.
-/

noncomputable section
open Filter Topology Module
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

variable {X Y H : Type*} [TopologicalSpace Y]
  [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- A continuous independent frame at a boundary point gives convergence of
its spanned subspace along every approaching map, including a diagonal.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5,
affine charts of the Grassmannian; Schmid, Invent. Math. 22 (1973), (4.12). -/
theorem boundary_frame_tendsto {r : ℕ} (σ : Fin r → Y → H) {y : Y}
    (hσ : ∀ i, ContinuousAt (fun u ↦ d1_coord H (σ i u)) y)
    (hli : LinearIndependent ℂ (fun i ↦ σ i y))
    {l : Filter X} {u : X → Y} (hu : Tendsto u l (𝓝 y)) :
    e1_SubspaceTendsto (fun x ↦ Submodule.span ℂ (Set.range fun i ↦ σ i (u x))) l
      (Submodule.span ℂ (Set.range fun i ↦ σ i y)) := by
  exact ⟨r, fun i x ↦ σ i (u x), fun i ↦ σ i y, hli, rfl,
    Eventually.of_forall fun _ ↦ rfl, fun i ↦ (hσ i).tendsto.comp hu⟩

omit [Module.Finite ℂ H] in
/-- The rank at the boundary equals the size of an independent extended frame.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5. -/
theorem boundary_frame_finrank {r : ℕ} {σ : Fin r → H}
    (hli : LinearIndependent ℂ σ) :
    finrank ℂ (Submodule.span ℂ (Set.range σ)) = r := by
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- A fixed action matrix on an extending frame passes to its limit. This can
be applied to each of the two conjugate K-eigenframes separately.
Source: Schmid, Invent. Math. 22 (1973), (4.12); continuity of the flat action
in a Grassmannian frame. -/
theorem boundary_frame_action {r : ℕ} (σ : Fin r → Y → H) {y : Y}
    {l : Filter X} [l.NeBot] {u : X → Y} (hu : Tendsto u l (𝓝 y))
    (hσ : ∀ i, ContinuousAt (fun v ↦ d1_coord H (σ i v)) y)
    (A : Module.End ℂ H) (a : Matrix (Fin r) (Fin r) ℂ)
    (ha : ∀ᶠ x in l, ∀ i, A (σ i (u x)) = ∑ j, a j i • σ j (u x)) :
    ∀ i, A (σ i y) = ∑ j, a j i • σ j y := by
  intro i
  let Ac := (d1_coord H).toLinearMap ∘ₗ A ∘ₗ (d1_coord H).symm.toLinearMap
  have hc : Continuous Ac := LinearMap.continuous_of_finiteDimensional Ac
  have hleft : Tendsto (fun x ↦ d1_coord H (A (σ i (u x)))) l
      (𝓝 (d1_coord H (A (σ i y)))) := by
    simpa only [Ac, Function.comp_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using hc.continuousAt.tendsto.comp ((hσ i).tendsto.comp hu)
  have hright : Tendsto (fun x ↦ d1_coord H (∑ j, a j i • σ j (u x))) l
      (𝓝 (d1_coord H (∑ j, a j i • σ j y))) := by
    simp only [map_sum, map_smul]
    exact tendsto_finsetSum _ fun j _ ↦ ((hσ j).tendsto.comp hu).const_smul _
  apply (d1_coord H).injective
  exact tendsto_nhds_unique hleft (hright.congr' (ha.mono fun x hx ↦ congrArg (d1_coord H) (hx i).symm))

omit [Module.Finite ℂ H] in
/-- The frame action equation implies stability of the limiting subspace.
Source: Schmid, Invent. Math. 22 (1973), (4.12); linearity of the flat action. -/
theorem boundary_frame_stable {r : ℕ} (σ : Fin r → H)
    (A : Module.End ℂ H) (a : Matrix (Fin r) (Fin r) ℂ)
    (ha : ∀ i, A (σ i) = ∑ j, a j i • σ j) :
    ∀ v ∈ Submodule.span ℂ (Set.range σ), A v ∈ Submodule.span ℂ (Set.range σ) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [ha i]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy hAx hAy => rw [map_add]; exact Submodule.add_mem _ hAx hAy
  | smul c x hx hAx => rw [map_smul]; exact Submodule.smul_mem _ c hAx

end HodgeLean.Foundations.Program
