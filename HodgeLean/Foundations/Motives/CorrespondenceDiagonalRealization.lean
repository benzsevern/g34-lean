module

public import HodgeLean.Foundations.Motives.CorrespondenceDiagonalSpecialization
public import HodgeLean.Foundations.Motives.CorrespondenceNormalizedCycleClass

@[expose] public section

/-! # Realization of normalized diagonal specialization
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace Classical
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every nonzero component of a proper prime intersection has the sum codimension. -/
theorem proper_prime_intersection_support_coheight
    (Y : Scheme.{0}) [IsNoetherian Y] (u v : Y)
    (hpr : a3i_MeetProperly Y u v) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (z : Y) (hz : z ∈ (a3i_intersectPrime Y u v).support) :
    Order.coheight z = (cV + cW : ℕ) := by
  unfold a3i_intersectPrime at hz
  obtain ⟨y, hy⟩ := a3c_exists_of_finsum_apply_ne_zero _ z hz
  split_ifs at hy with hcomp
  · have hz' : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι y = z := by
      by_contra hne
      exact hy (by rw [Function.locallyFinsuppWithin.single_apply,
        ite_eq_right (Ne.symm hne)])
    rw [← hz', hpr y hcomp, hcV, hcW]
    push_cast
    rfl
  · exact (hy rfl).elim

/-- The actual normalized diagonal pullback realizes as the literal Serre intersection cycle. -/
theorem diagonal_intersection_cycle_realization
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u v : X.left) (hpr : a3i_MeetProperly X.left u v) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an (pullback.fst X.hom X.hom ≫ X.hom))
      (a3b4_cycleSupport (pullback.fst X.hom X.hom ≫ X.hom)
        (a3b3_imageCycle (a3b3_productIdeal X.hom u v).subschemeι inferInstance))ᶜ)
      (2 * (cV + cW)))
    (hβ : a3b4_IsCycleClass (pullback.fst X.hom X.hom ≫ X.hom)
      (a3b3_imageCycle (a3b3_productIdeal X.hom u v).subschemeι inferInstance) (cV + cW) β) :
    ∃ h, singularToFieldCohomology ℚ X (2 * (cV + cW))
      (relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
          (a3b4_cycleSupport X.hom (a3i_intersectPrime X.left u v))ᶜ) (2 * (cV + cW))
        (relativeCohomologyMap ℚ (2 * (cV + cW))
          (a3b4_supportPairMap
            (a3b4_anMap (q' := pullback.fst X.hom X.hom ≫ X.hom)
              (pullback.diagonal X.hom) (by simp))
            (a3b4_cycleSupport X.hom (a3i_intersectPrime X.left u v)) _ h) β)) =
      ccm3_cycleClass X (cV + cW) (a3i_intersectPrime X.left u v) := by
  obtain ⟨h, hh⟩ := diagonal_intersection_cycle_normalized u v hpr cV cW hcV hcW β hβ
  refine ⟨h, ?_⟩
  exact normalized_cycle_absolute_comparison X (a3i_intersectPrime X.left u v) (cV + cW)
    (fun ξ hξ => (proper_prime_intersection_support_coheight X.left u v hpr cV cW
      hcV hcW ξ hξ).symm.le) _ hh

end HodgeLean.Foundations.Motives
