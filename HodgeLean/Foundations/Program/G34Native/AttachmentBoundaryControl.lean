module

public import HodgeLean.Foundations.Program.G34Native.AttachmentRealization

@[expose] public section

/-! # Boundary control for labelled characteristic maps -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Every model triangle boundary maps into the actual edge skeleton.
Source: Hatcher, Algebraic Topology, §2.1; the face equations of a delta map. -/
theorem attachment_triangle_boundary_mem {G T : Type} [Group G] [TopologicalSpace T]
    {r : ℕ} {g : Fin r → G} (F : hg8_DeltaMap g T) (τ : hg2_Tri G r)
    (a : StdSimplex ℝ (Fin 3)) (ha : a ∈ hg8_bd) : F.tri τ a ∈ hg8_skel1 F := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨b, hb⟩ := hg8_face_preimage a k hk
  let t := StdSimplex.homeomorphI b
  have hp : hg8_facePt k t = a := by
    change StdSimplex.map k.succAbove (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI b)) = a
    rw [Homeomorph.symm_apply_apply, hb]
  have hf : hg5_face (F.tri τ) k = F.edge (attachmentFace g τ k) := by
    fin_cases k
    · simpa [attachmentFace] using (F.faces τ).1
    · simpa [attachmentFace] using (F.faces τ).2.1
    · simpa [attachmentFace] using (F.faces τ).2.2
  apply Or.inr
  refine Set.mem_iUnion.mpr ⟨attachmentFace g τ k, t, ?_⟩
  have he := congrArg (fun f : C(unitInterval, T) => f t) hf
  change F.tri τ (hg8_facePt k t) = F.edge (attachmentFace g τ k) t at he
  exact (hp ▸ he).symm

#print axioms attachment_triangle_boundary_mem
end HodgeLean.Foundations.Program.G34Native
