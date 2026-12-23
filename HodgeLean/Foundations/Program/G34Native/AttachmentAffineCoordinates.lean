module

public import HodgeLean.Foundations.Program.G34Native.AttachmentTriangleIncidence
public import HodgeLean.Foundations.Program.G34Native.AttachmentRealizationMap

@[expose] public section

/-! # Affine coordinates on the labelled realization -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Affine interpolation on a triangle restricts to linear interpolation on each ordered face.
Source: Hatcher, Algebraic Topology, §2.1; barycentric coordinates on the standard simplex. -/
theorem attachment_affine_face (w : Fin 3 → ℝ) (k : Fin 3) (t : unitInterval) :
    (∑ j : Fin 3, (hg8_facePt k t).weights j * w j) =
      (1 - (t : ℝ)) * w (k.succAbove 0) + (t : ℝ) * w (k.succAbove 1) := by
  rw [Fin.sum_univ_succAbove _ k, hg8_facePt_weight_self, zero_mul, zero_add]
  simp only [hg8_facePt_weight_succAbove, Fin.sum_univ_two,
    (hg8_homeomorphI_symm_weights t).1, (hg8_homeomorphI_symm_weights t).2]

#print axioms attachment_affine_face

/-- Arbitrary real vertex values extend to compatible affine characteristic maps.
Source: Hatcher, Algebraic Topology, §2.1; barycentric interpolation on simplices. -/
def attachmentAffineDelta {G : Type} [Group G] {r : ℕ} (g : Fin r → G)
    (hprod : (List.ofFn g).prod = 1) (w : hg2_Vert g → ℝ) : hg8_DeltaMap g ℝ := by
  let e (ε : hg2_Edge G r) : C(unitInterval, ℝ) :=
    ⟨fun t => (1 - (t : ℝ)) * w (hg2_src g ε) + (t : ℝ) * w (hg2_tgt g ε), by fun_prop⟩
  let f (τ : hg2_Tri G r) : C(StdSimplex ℝ (Fin 3), ℝ) :=
    ⟨fun a => ∑ j : Fin 3, a.weights j * w (attachmentTriangleVertices g τ j),
      continuous_finsetSum _ (fun j _ => (hg8_weights_continuous j).mul continuous_const)⟩
  refine ⟨f, e, w, ?_, ?_⟩
  · intro τ
    have hf (k : Fin 3) : hg5_face (f τ) k = e (attachmentFace g τ k) := by
      ext t
      change (∑ j : Fin 3, (hg8_facePt k t).weights j * w (attachmentTriangleVertices g τ j)) =
        (1 - (t : ℝ)) * w (hg2_src g (attachmentFace g τ k)) +
          (t : ℝ) * w (hg2_tgt g (attachmentFace g τ k))
      rw [(attachment_face_endpoints g hprod τ k).1, (attachment_face_endpoints g hprod τ k).2]
      exact attachment_affine_face _ _ _
    exact ⟨by simpa [attachmentFace] using hf 0,
      by simpa [attachmentFace] using hf 1,
      by simpa [attachmentFace] using hf 2⟩
  · intro ε
    constructor <;> simp [e]

#print axioms attachmentAffineDelta
end HodgeLean.Foundations.Program.G34Native
