module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentClassIso
public import HodgeLean.Foundations.Motives.CorrespondenceCycleLinear

@[expose] public section

/-! # Actual cycle pushforward under an algebraic isomorphism
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pushforward of a pure rational cycle under an isomorphism realizes as
inverse pullback, retaining all coefficients.
Source: Fulton, Intersection Theory, §§1.4 and 19.1. -/
theorem cycleClass_pushforward_iso {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsIso f] (p : ℕ) (c : AlgebraicCycle X.left ℚ)
    (hc : c ∈ a3i_codimCycles X.left ℚ p) :
    ccm3_cycleClass Y p (a1p_pushforward f.left c) =
      homPullback (inv f) (2 * p) (ccm3_cycleClass X p c) := by
  classical
  letI : IsIso f.left := by
    change IsIso ((Over.forget (Spec ↧ℂ)).map f)
    infer_instance
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let F := (cycleClassAddHom Y p).comp (a2_pushforwardHom f.left ℚ)
  let G := (homPullback (inv f) (2 * p)).toAddMonoidHom.comp (cycleClassAddHom X p)
  have hfin : (Function.support fun z : X.left =>
      (Function.locallyFinsuppWithin.single z (c z) : AlgebraicCycle X.left ℚ)).Finite :=
    c.finite_support.subset (fun z hz hcz => hz (by
      simp only [hcz, Function.locallyFinsuppWithin.single_zero]))
  have hfg (z : X.left) : F (Function.locallyFinsuppWithin.single z (c z)) =
      G (Function.locallyFinsuppWithin.single z (c z)) := by
    by_cases hcz : c z = 0
    · simp only [hcz, Function.locallyFinsuppWithin.single_zero, map_zero]
    have hz : Order.coheight z = p := hc z hcz
    have hy : Order.coheight (f.left z) = p :=
      (coheight_eq_of_isOpenImmersion f.left).trans hz
    have hdeg : a1p_degree f.left z = 1 :=
      (a2g_degree_eq_one_of_retraction f.left (inv f.left) (IsIso.hom_inv_id _) z).1
    change ccm3_cycleClass Y p (a1p_pushforward f.left
      (Function.locallyFinsuppWithin.single z (c z))) =
        homPullback (inv f) (2 * p) (ccm3_cycleClass X p
          (Function.locallyFinsuppWithin.single z (c z)))
    rw [a1p_pushforward_single, hdeg, Nat.cast_one, mul_one,
      cycleClass_single Y p (f.left z) hy (c z), cycleClass_single X p z hz (c z),
      map_smul, component_class_iso_inverse f p z hz hy]
  change F c = G c
  rw [a2g_eq_finsum_single c c.finite_support, map_finsum F hfin, map_finsum G hfin]
  exact finsum_congr hfg

#print axioms cycleClass_pushforward_iso
end HodgeLean.Foundations.Motives
