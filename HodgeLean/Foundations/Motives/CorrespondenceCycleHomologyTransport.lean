module

public import HodgeLean.Foundations.Motives.CorrespondenceRationalCycleHomology

@[expose] public section

/-! # Detecting actual cycle homology transport by the retained pairing
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Transport of the actual canonical homology classes is detected by all complementary field classes. -/
theorem rationalCycleHomologyClass_transport_iff
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q k : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hpk : p + k = nX) (hqk : q + k = nY)
    (f : X ⟶ Y) (c : AlgebraicCycle X.left ℚ) (d : AlgebraicCycle Y.left ℚ) :
    rationalCycleHomologyClass Y nY q k hY hqk d =
        homologyMap ℚ (2 * k) (TopCat.ofHom (Point.continuousMap f))
          (rationalCycleHomologyClass X nX p k hX hpk c) ↔
      ∀ b : HQ Y (2 * k),
        pairing Y nY q k hqk (ccm3_cycleClass Y q d) b =
          pairing X nX p k hpk (ccm3_cycleClass X p c) (homPullback f (2 * k) b) := by
  have hc (b : HQ Y (2 * k)) :
      cupComparison X (2 * k) (homPullback f (2 * k) b) =
        cohomologyMap ℚ (2 * k) (TopCat.ofHom (Point.continuousMap f))
          (cupComparison Y (2 * k) b) := by
    simp only [homPullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  have hleft (b : HQ Y (2 * k)) :
      cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint Y)) (2 * k)
        (cupComparison Y (2 * k) b) (rationalCycleHomologyClass Y nY q k hY hqk d) =
      pairing Y nY q k hqk (ccm3_cycleClass Y q d) b :=
    canonicalTopCycle_cap_evaluation Y nY q k hY hqk _ b
  have hright (b : HQ Y (2 * k)) :
      cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint Y)) (2 * k)
        (cupComparison Y (2 * k) b)
        (homologyMap ℚ (2 * k) (TopCat.ofHom (Point.continuousMap f))
          (rationalCycleHomologyClass X nX p k hX hpk c)) =
      pairing X nX p k hpk (ccm3_cycleClass X p c) (homPullback f (2 * k) b) := by
    rw [← cohomologyEquivDualHomology_cohomologyMap, ← hc]
    exact canonicalTopCycle_cap_evaluation X nX p k hX hpk _ _
  constructor
  · intro h b
    exact (hleft b).symm.trans
      ((congrArg (fun z => cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint Y))
        (2 * k) (cupComparison Y (2 * k) b) z) h).trans (hright b))
  · intro h
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
    intro l
    obtain ⟨b, rfl⟩ := ((cupComparison Y (2 * k)).trans
      (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint Y)) (2 * k))).surjective l
    change cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint Y)) (2 * k)
      (cupComparison Y (2 * k) b)
      (rationalCycleHomologyClass Y nY q k hY hqk d -
        homologyMap ℚ (2 * k) (TopCat.ofHom (Point.continuousMap f))
          (rationalCycleHomologyClass X nX p k hX hpk c)) = 0
    rw [map_sub, hleft, hright, h b, sub_self]

/-- The general prime trace comparison is precisely the generic-degree transport
law for the canonical ordinary homology classes. -/
theorem prime_pushforward_trace_iff_homology_degree
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) [IsProper f.left]
    (z : X.left) (hz : Order.coheight z = p) :
    (∀ b : HQ Y (2 * (nY - q)),
      pairing Y nY q (nY - q) (by omega)
          (ccm3_cycleClass Y q (a1p_pushforward f.left
            (Function.locallyFinsuppWithin.single z (1 : ℚ)))) b =
        pairing X nX p (nY - q) (by omega)
          (cycleComponentSheafClass X z hz) (homPullback f (2 * (nY - q)) b)) ↔
      (a1p_degree f.left z : ℚ) •
          rationalCycleHomologyClass Y nY q (nY - q) hY (by omega)
            (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ)) =
        homologyMap ℚ (2 * (nY - q)) (TopCat.ofHom (Point.continuousMap f))
          (rationalCycleHomologyClass X nX p (nY - q) hX (by omega)
            (Function.locallyFinsuppWithin.single z (1 : ℚ))) := by
  have h := rationalCycleHomologyClass_transport_iff X Y nX nY p q (nY - q)
    hX hY (by omega) (by omega) f
    (Function.locallyFinsuppWithin.single z (1 : ℚ))
    (a1p_pushforward f.left (Function.locallyFinsuppWithin.single z (1 : ℚ)))
  rw [rationalCycleHomologyClass_pushforward_single] at h
  simpa only [cycleClass_single X p z hz 1, one_smul] using h.symm

end HodgeLean.Foundations.Motives
