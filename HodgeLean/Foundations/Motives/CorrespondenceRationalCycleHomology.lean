module

public import HodgeLean.Adapters.CyclePushforward
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalTopCycle
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange
public import HodgeLean.Foundations.Motives.CorrespondenceCycleLinear

@[expose] public section

/-! # Actual rational cycle classes in ordinary singular homology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained rational cycle realization capped by the uniquely trace-normalized top class. -/
def rationalCycleHomologyClass (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p k : ℕ) (hX : TopologicalSpace.dim X.left = n) (hpk : p + k = n)
    (c : AlgebraicCycle X.left ℚ) : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * k) :=
  complementaryCap X n p k hpk (canonicalTopCycle X n hX) (ccm3_cycleClass X p c)

/-- A coefficient-one prime gives the cap of its actual component class. -/
theorem rationalCycleHomologyClass_single (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p k : ℕ) (hX : TopologicalSpace.dim X.left = n) (hpk : p + k = n)
    (z : X.left) (hz : Order.coheight z = p) :
    rationalCycleHomologyClass X n p k hX hpk
        (Function.locallyFinsuppWithin.single z (1 : ℚ)) =
      complementaryCap X n p k hpk (canonicalTopCycle X n hX)
        (cycleComponentSheafClass X z hz) := by
  unfold rationalCycleHomologyClass
  rw [cycleClass_single X p z hz 1, one_smul]

/-- Coefficientwise rational scaling gives the same scaling in ordinary homology. -/
theorem rationalCycleHomologyClass_mapRange (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p k : ℕ) (hX : TopologicalSpace.dim X.left = n) (hpk : p + k = n)
    (r : ℚ) (c : AlgebraicCycle X.left ℚ) :
    rationalCycleHomologyClass X n p k hX hpk (c.mapRange (r * ·) (mul_zero r)) =
      r • rationalCycleHomologyClass X n p k hX hpk c := by
  unfold rationalCycleHomologyClass
  rw [(ccm6_cycleClass_linear_aux X p r c 0).2, map_smul]

/-- The algebraic pushforward side retains the exact generic degree in its homology class. -/
theorem rationalCycleHomologyClass_pushforward_single {X Y : Over (Spec ↧ℂ)}
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n p k : ℕ) (hY : TopologicalSpace.dim Y.left = n) (hpk : p + k = n)
    (f : X ⟶ Y) [QuasiCompact f.left] (z : X.left) :
    rationalCycleHomologyClass Y n p k hY hpk
        (a1p_pushforward f.left (Function.locallyFinsuppWithin.single z (1 : ℚ))) =
      (a1p_degree f.left z : ℚ) • rationalCycleHomologyClass Y n p k hY hpk
        (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ)) := by
  rw [a1p_pushforward_single, one_mul]
  have hscale : (Function.locallyFinsuppWithin.single (f.left z) (a1p_degree f.left z : ℚ) :
      AlgebraicCycle Y.left ℚ) =
      (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ)).mapRange
        ((a1p_degree f.left z : ℚ) * ·) (mul_zero _) := by
    ext y
    simp only [Function.locallyFinsuppWithin.mapRange_apply,
      Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> simp
  rw [hscale, rationalCycleHomologyClass_mapRange]

end HodgeLean.Foundations.Motives
