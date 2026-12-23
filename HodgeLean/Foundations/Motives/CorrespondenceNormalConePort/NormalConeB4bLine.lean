module

public import HodgeLean.Adapters.NormalConeB4aDefs

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

theorem a3b4b_linePoint_left (z : a3b4_an (a3b2_lineToBase ℂ)) :
    z.left = a3b2_point ℂ (a3b4a_lineCoord z) := by
  have hw : z.left ≫ a3b2_lineToBase ℂ = 𝟙 _ := Over.w z
  obtain ⟨φ, hφ⟩ := Spec.map_surjective z.left
  have hC : CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ) ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, Spec.map_id]
    exact hw
  have hφe : φ = CommRingCat.ofHom (Polynomial.evalRingHom (φ.hom Polynomial.X)) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      have := congrArg (fun ψ => ψ.hom a) hC
      simpa using this
    · simp
  have hz : z.left = a3b2_point ℂ (φ.hom Polynomial.X) := by
    rw [← hφ]
    exact congrArg Spec.map hφe
  have hz' : z = a3b4_anMap (q' := a3b2_lineToBase ℂ) (a3b2_point ℂ (φ.hom Polynomial.X))
      (a3b4a_point_lineToBase _) (𝟙 _) := by
    apply Over.OverMorphism.ext
    change z.left = 𝟙 _ ≫ _
    rw [Category.id_comp, hz]
    rfl
  rw [hz, hz', a3b4a_lineCoord_point]

end HodgeLean.Adapters
