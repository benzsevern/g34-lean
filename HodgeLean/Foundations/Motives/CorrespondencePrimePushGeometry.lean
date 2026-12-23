module

public import HodgeLean.Foundations.Motives.CorrespondenceCycleLinear
public import HodgeLean.Foundations.Motives.CorrespondencePushGrading
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange
public import HodgeLean.Adapters.IntersectionProductMoving

@[expose] public section

/-! # Codimension of the nonzero generic-degree image of a prime
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A nonzero proper generic degree puts the image prime in the required target codimension. -/
theorem prime_push_nonzero_degree_coheight
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) [IsProper f.left]
    (z : X.left) (hz : Order.coheight z = p) (hdeg : a1p_degree f.left z ≠ 0) :
    Order.coheight (f.left z) = q := by
  let c : AlgebraicCycle X.left ℚ := Function.locallyFinsuppWithin.single z 1
  have hc : c ∈ a3i_codimCycles X.left ℚ p := a3m_single_mem_codimCycles X.left p z hz
  have hdim : a1p_pushforward f.left c ∈ a2_dimCycles Y.left ℚ (nY - q) := by
    have heq : nX - p = nY - q := by omega
    simpa only [heq] using a2_pushforward_mem_dimCycles f ℚ (nX - p) c
      (codimCycles_le_dimensionCycles X nX p hX hp hc)
  have hcod := dimensionCycles_le_codimCycles Y nY q hY hq hdim
  apply hcod (f.left z)
  dsimp only [c]
  rw [a1p_pushforward_single, one_mul]
  simpa only [Function.locallyFinsuppWithin.single_apply, ite_true] using
    (Nat.cast_ne_zero.mpr hdeg : (a1p_degree f.left z : ℚ) ≠ 0)

/-- The cohomological algebraic pushforward has its literal generic-degree
coefficient, with the zero branch for an image in another codimension. -/
theorem prime_pushforward_cycleClass_formula
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) [IsProper f.left]
    (z : X.left) (hz : Order.coheight z = p) :
    ccm3_cycleClass Y q (a1p_pushforward f.left
      (Function.locallyFinsuppWithin.single z (1 : ℚ))) =
      if h : Order.coheight (f.left z) = q then
        (a1p_degree f.left z : ℚ) • cycleComponentSheafClass Y (f.left z) h else 0 := by
  rw [a1p_pushforward_single, one_mul]
  split_ifs with hheight
  · exact cycleClass_single Y q (f.left z) hheight (a1p_degree f.left z : ℚ)
  · have hdeg : a1p_degree f.left z = 0 := by
      by_contra hne
      exact hheight (prime_push_nonzero_degree_coheight X Y nX nY p q hX hY hp hq hd f z hz hne)
    have he : ccm3_cycleClass Y q (0 : AlgebraicCycle Y.left ℚ) = 0 :=
      (cycleClassAddHom Y q).map_zero
    simpa [hdeg] using he

end HodgeLean.Foundations.Motives
