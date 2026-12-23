module

public import HodgeLean.Foundations.Motives.CorrespondenceImageCycleIsoInverse
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange

@[expose] public section

/-! # The literal prime component class under an ambient isomorphism
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Inverse ambient pullback transports the original prime class, with its
coefficient one and its original reduced component.
Source: Fulton, Intersection Theory, §19.1. -/
theorem component_class_iso_inverse {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsIso f] (p : ℕ) (z : X.left)
    (hz : Order.coheight z = p) (hfy : Order.coheight (f.left z) = p) :
    homPullback (inv f) (2 * p) (cycleComponentSheafClass X z hz) =
      cycleComponentSheafClass Y (f.left z) hfy := by
  classical
  letI : IsIso f.left := by
    change IsIso ((Over.forget (Spec ↧ℂ)).map f)
    infer_instance
  let g := (ccm3_primeIdeal X.left z).subschemeι
  have hg : g (genericPoint (ccm3_primeIdeal X.left z).subscheme) = z :=
    a2g_primeIdeal_genericPoint z
  have hs : a3b3_imageCycle g (isNoetherian_of_isProjective X) =
      Function.locallyFinsuppWithin.single z (1 : ℚ) := by
    rw [imageCycle_integral_eq_single, hg]
  have ht : a3b3_imageCycle (g ≫ f.left) (isNoetherian_of_isProjective Y) =
      Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ) := by
    rw [imageCycle_integral_eq_single, Scheme.Hom.comp_apply, hg]
  have hp : ∀ x, a3b3_imageCycle (g ≫ f.left) (isNoetherian_of_isProjective Y) x ≠ 0 →
      Order.coheight x = (p : ℕ∞) := by
    intro x hx
    rw [ht] at hx
    by_cases he : x = f.left z
    · simpa only [he] using hfy
    · simp only [Function.locallyFinsuppWithin.single_apply, he, Ne.symm he,
        ite_false, ne_eq, not_true_eq_false] at hx
  have he := imageCycle_realization_iso_inverse f g
    (isNoetherian_of_isProjective X) (isNoetherian_of_isProjective Y) p hp
  rw [hs, ht, cycleClass_single X p z hz 1, cycleClass_single Y p (f.left z) hfy 1,
    one_smul, one_smul] at he
  exact he

#print axioms component_class_iso_inverse
end HodgeLean.Foundations.Motives
