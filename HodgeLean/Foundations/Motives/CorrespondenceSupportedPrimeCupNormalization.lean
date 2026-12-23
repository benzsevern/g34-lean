module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ComponentNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ExteriorNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceDiagonalSpecialization

@[expose] public section

/-! # Normalization of the actual supported prime cup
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

/-- The actual supported cup normalizes the literal Serre intersection cycle. -/
theorem supported_prime_cup_intersection_normalized
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℕ) (h : 2 * p + 2 * q = 2 * (p + q)) (x y : X.left)
    (hx : Order.coheight x = p) (hy : Order.coheight y = q)
    (hxy : a3i_MeetProperly X.left x y) :
    ∃ hS : ((cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y :
          Closeds (ComplexPoint X)) : Set (ComplexPoint X)) ⊆
        a3b4_cycleSupport X.hom (a3i_intersectPrime X.left x y),
      a3b4_IsCycleClass X.hom (a3i_intersectPrime X.left x y) (p + q)
        (a3b5_enlarge (T := a3b4_an X.hom) hS (2 * (p + q))
          (ccm16_supportedComparison X (cycleComponentAnalyticClosedSupport X x ⊓
            cycleComponentAnalyticClosedSupport X y) (2 * (p + q))
            (h ▸ ccm16_supportedCup X (cycleComponentAnalyticClosedSupport X x)
              (cycleComponentAnalyticClosedSupport X y) (2 * p) (2 * q)
              (cycleComponentSupportedInjectiveClass X x hx)
              (cycleComponentSupportedInjectiveClass X y hy)))) := by
  obtain ⟨hSX, hCX⟩ := a3b5_componentClass_isCycleClass_aux X p x hx
  obtain ⟨hSY, hCY⟩ := a3b5_componentClass_isCycleClass_aux X q y hy
  let SX := cycleComponentAnalyticClosedSupport X x
  let SY := cycleComponentAnalyticClosedSupport X y
  let βX := ccm16_supportedComparison X SX (2 * p)
    (cycleComponentSupportedInjectiveClass X x hx)
  let βY := ccm16_supportedComparison X SY (2 * q)
    (cycleComponentSupportedInjectiveClass X y hy)
  obtain ⟨hSP, hCP⟩ := a3b5_exterior_isCycleClass_aux x y p q hx hy SX SY hSX hSY
    βX βY hCX hCY h
  obtain ⟨hγ, hclass⟩ := diagonal_intersection_cycle_normalized
    x y hxy p q hx hy _ hCP
  let δ := a3b4_anMap (q := X.hom) (q' := pullback.fst X.hom X.hom ≫ X.hom)
    (pullback.diagonal X.hom) (by simp)
  have hS : ((SX ⊓ SY : Closeds (ComplexPoint X)) : Set (ComplexPoint X)) ⊆
      a3b4_cycleSupport X.hom (a3i_intersectPrime X.left x y) := by
    intro a ha
    apply hγ a
    apply hSP
    constructor
    · change a3b4_anMap (pullback.fst X.hom X.hom) rfl (δ a) ∈ SX
      rw [a3b4b_anMap_retract (pullback.diagonal X.hom) (pullback.fst X.hom X.hom)
        (by simp) rfl (pullback.diagonal_fst X.hom) a]
      exact ha.1
    · change a3b4_anMap (pullback.snd X.hom X.hom) pullback.condition.symm (δ a) ∈ SY
      rw [a3b4b_anMap_retract (pullback.diagonal X.hom) (pullback.snd X.hom X.hom)
        (by simp) pullback.condition.symm (pullback.diagonal_snd X.hom) a]
      exact ha.2
  refine ⟨hS, ?_⟩
  obtain ⟨hδ, hcup⟩ := a3b4_diagonal_cup X.hom SX SY (2 * p) (2 * q) βX βY
  rw [a3b5_supportedComparison_cup_cast]
  change a3b4_IsCycleClass X.hom (a3i_intersectPrime X.left x y) (p + q)
    (a3b5_enlarge hS (2 * (p + q))
      (h ▸ ccm15_relativeCup (a3b4_an X.hom) SX SY (2 * p) (2 * q) βX βY))
  rw [← hcup, ← a3b5_relativeMap_cast]
  unfold a3b5_enlarge at hclass ⊢
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp] at hclass ⊢
  convert hclass using 2
  congr 1

end HodgeLean.Foundations.Motives
