module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedRealization
public import HodgeLean.Foundations.Motives.CorrespondencePrimeAmbientFibreCardinality
public import HodgeLean.Foundations.Motives.CorrespondenceProductImageSupportFibre
public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportComparisonPair

@[expose] public section

/-! # Original projection support fibres with their residue-degree cardinality -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Adapters AlgebraicTopology.Singular Classical
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual product-coordinate prime support has original residue-degree
fibre cardinality off an algebraic boundary omitting its image generic point.
Source: Fulton, Intersection Theory, §1.4, proper generic degree. -/
theorem projection_prime_support_fibre_cardinality_off_boundary
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (w : (gagam_product X Y).left)
    (hdeg : a1p_degree (CartesianMonoidalCategory.snd X Y).left w ≠ 0) :
    let P := gagam_product X Y
    let T := (complexPointProdHomeomorph X Y) ''
      a3b4_cycleSupport P.hom (Function.locallyFinsuppWithin.single w (1 : ℚ))
    let s := CartesianMonoidalCategory.snd X Y
    ∃ B : Closeds Y.left, (B : Set Y.left) ⊆ closure ({s.left w} : Set Y.left) ∧
      s.left w ∉ B ∧
      ∀ x : ComplexPoint Y,
        x ∈ a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single (s.left w) (1 : ℚ)) →
        x.underlying ∉ B →
        Nat.card {a : ComplexPoint X | (a, x) ∈ T} = a1p_degree s.left w := by
  let P := gagam_product X Y
  let s := CartesianMonoidalCategory.snd X Y
  letI : IsProper s.left := by
    change IsProper (Limits.pullback.snd X.hom Y.hom)
    infer_instance
  let SΓ := a3b4_cycleSupport P.hom (Function.locallyFinsuppWithin.single w (1 : ℚ))
  obtain ⟨B, hB, hwB, hcard⟩ := prime_ambient_supported_fibre_cardinality_off_boundary s w
    (Nat.pos_of_ne_zero hdeg)
  refine ⟨B, hB, hwB, ?_⟩
  intro x hx hxB
  have hx' : x ∈ cycleComponentSupport Y (s.left w) := by
    rwa [← prime_cycle_analytic_support]
  have hc := hcard x hx' hxB
  have hp := card_product_image_support_fibre (complexPointProdHomeomorph X Y).toEquiv SΓ x
  have hs : {z : ComplexPoint P | z ∈ SΓ ∧ (complexPointProdHomeomorph X Y z).2 = x} =
      {z : ComplexPoint P | z ∈ cycleComponentSupport P w ∧ Point.map s z = x} := by
    ext z
    change (z ∈ a3b4_cycleSupport P.hom (Function.locallyFinsuppWithin.single w (1 : ℚ)) ∧
      Point.map s z = x) ↔ (z ∈ cycleComponentSupport P w ∧ Point.map s z = x)
    rw [prime_cycle_analytic_support]
  have hh := congrArg (fun T : Set (ComplexPoint P) => Nat.card T) hs
  exact hp.trans (hh.trans hc)

end HodgeLean.Foundations.Motives
