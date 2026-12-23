module

public import HodgeLean.Foundations.Motives.CorrespondenceCompressedProductChart
public import HodgeLean.Foundations.Motives.CorrespondenceProductChartTransition
public import HodgeLean.Foundations.Motives.CorrespondenceDifferentiableChartOrientation

@[expose] public section

/-! # Exact local orientation of compressed product coordinates -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Original compressed product coordinates and analytic product coordinates
induce the same exact chart-local orientation. -/
theorem compressedProductChart_localClass_eq
    (n r : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    (l : OpenPartialHomeomorph M (Fin n → ℂ))
    (hl : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω l l.source)
    (e : OpenPartialHomeomorph (M × (Fin r → ℂ)) (Fin (n + r) → ℂ))
    (he : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin r → ℂ))
      𝓘(ℂ, Fin (n + r) → ℂ) ω e e.source)
    (x : M) (hx : x ∈ l.source) (hxe : (x, (0 : Fin r → ℂ)) ∈ e.source) :
    localClassOfChart (n + r) (compressedProductChart n r l x hx) (x, 0)
      (mem_compressedProductChart_source n r l x hx) =
      localClassOfChart (n + r) e (x, 0) hxe := by
  let a := a3b5_appendCoordinatesEquiv n r
  let b := OpenPartialHomeomorph.univBall (l x) (chartRadius n l x hx)
  have hb : DifferentiableAt ℂ b (0 : Fin n → ℂ) :=
    ((piHasFDerivAt_iff_normed n _ _ _).mp
      (hasFDerivAt_univBall_complex n (l x) _ (chartRadius_pos n l x hx))).differentiableAt
  have hbi : DifferentiableAt ℂ b.symm (l x) :=
    ((piHasFDerivAt_iff_normed n _ _ _).mp
      (hasFDerivAt_univBall_symm_complex n (l x) _ (chartRadius_pos n l x hx))).differentiableAt
  have hf := differentiableAt_product_chart_transition n r l hl e he x hx hxe
  have hg := differentiableAt_inverse_product_chart_transition n r l hl e he x hx hxe
  apply localClassOfChart_eq_of_differentiableAt_transition
  · rw [compressedProductChart_zero]
    have hp : DifferentiableAt ℂ (Prod.map b id) (0 : (Fin n → ℂ) × (Fin r → ℂ)) :=
      DifferentiableAt.prodMap (0 : (Fin n → ℂ) × (Fin r → ℂ)) hb differentiableAt_id
    have hb0 : (Prod.map b id) (0 : (Fin n → ℂ) × (Fin r → ℂ)) = (l x, 0) := by
      change (b 0, (0 : Fin r → ℂ)) = (l x, 0)
      rw [show b 0 = l x from OpenPartialHomeomorph.univBall_apply_zero _ _]
    have hf' : DifferentiableAt ℂ (fun z : (Fin n → ℂ) × (Fin r → ℂ) =>
        e (l.symm z.1, z.2)) ((Prod.map b id) (0 : (Fin n → ℂ) × (Fin r → ℂ))) := by
      rw [hb0]
      exact hf
    have hm := hf'.comp (0 : (Fin n → ℂ) × (Fin r → ℂ)) hp
    have hm' : DifferentiableAt ℂ
        ((fun z : (Fin n → ℂ) × (Fin r → ℂ) => e (l.symm z.1, z.2)) ∘ Prod.map b id)
        (a.symm (0 : Fin (n + r) → ℂ)) := by
      rw [a.symm.map_zero]
      exact hm
    change DifferentiableAt ℂ (fun v => e (l.symm (b (a.symm v).1), (a.symm v).2)) 0
    exact hm'.comp 0 a.symm.differentiableAt
  · have hg' : DifferentiableAt ℂ
        (fun z : Fin (n + r) → ℂ => (l (e.symm z).1, (e.symm z).2)) (e (x, 0)) := hg
    have hp : DifferentiableAt ℂ (Prod.map b.symm id) (l x, (0 : Fin r → ℂ)) :=
      DifferentiableAt.prodMap (l x, (0 : Fin r → ℂ)) hbi differentiableAt_id
    have hp' : DifferentiableAt ℂ (Prod.map b.symm id)
        (l (e.symm (e (x, (0 : Fin r → ℂ)))).1,
          (e.symm (e (x, (0 : Fin r → ℂ)))).2) := by
      rw [e.left_inv hxe]
      exact hp
    have h := a.differentiableAt.comp (e (x, 0)) (hp'.comp (e (x, 0)) hg')
    change DifferentiableAt ℂ (fun v => a (b.symm (l (e.symm v).1), (e.symm v).2)) (e (x, 0))
    exact h

end HodgeLean.Foundations.Motives
