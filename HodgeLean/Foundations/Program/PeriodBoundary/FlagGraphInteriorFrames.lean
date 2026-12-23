module

public import HodgeLean.Foundations.Program.VariationHodgeDefs

@[expose] public section


noncomputable section
open Topology Manifold
open scoped ContDiff
namespace HodgeLean.Foundations.Program

/-- Local frames on an open submanifold can be read in ambient vector-space coordinates. -/
theorem flag_graph_interior_frames
    {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    (I : TopologicalSpace.Opens D) (G : I → Submodule ℂ H)
    (hG : d1_IsHolomorphicFamilyOn D G Set.univ) (b : I) :
    ∃ W : Set D, IsOpen W ∧ b.val ∈ W ∧ ∃ hWI : W ⊆ I,
      ∃ (m : ℕ) (σ : Fin m → D → H),
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord H (σ i u)) W) ∧
        ∀ u (hu : u ∈ W), LinearIndependent ℂ (fun i ↦ σ i u) ∧
          Submodule.span ℂ (Set.range fun i ↦ σ i u) = G ⟨u, hWI hu⟩ := by
  classical
  obtain ⟨O, hO, hbO, _, m, s, hs, hspan⟩ := hG b (Set.mem_univ _)
  let W : Set D := Subtype.val '' O
  have hWI : W ⊆ I := fun _ hx ↦ by obtain ⟨x, _, rfl⟩ := hx; exact x.property
  let σ : Fin m → D → H := fun i ↦ Subtype.val.extend (s i) 0
  have hσ (i : Fin m) (x : I) : σ i x = s i x := by
    exact Subtype.val_injective.extend_apply _ _ _
  refine ⟨W, I.isOpen.isOpenMap_subtype_val _ hO, ⟨b, hbO, rfl⟩, hWI,
    m, σ, ?_, ?_⟩
  · intro i u hu
    obtain ⟨x, hx, rfl⟩ := hu
    have hd := (hs i).contMDiffAt (hO.mem_nhds hx)
    have heq : (fun x : I ↦ d1_coord H (σ i x)) = (d1_coord H ∘ s i) := by
      funext x
      rw [hσ]
      rfl
    rw [← heq] at hd
    have hd' := (contMDiffAt_subtype_iff (U := I)
      (f := fun u : D ↦ d1_coord H (σ i u)) (x := x)).mp hd
    rw [contMDiffAt_iff_contDiffAt] at hd'
    exact hd'.analyticAt
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := hu
    simpa only [hσ] using hspan x hx

#print axioms flag_graph_interior_frames
end HodgeLean.Foundations.Program
