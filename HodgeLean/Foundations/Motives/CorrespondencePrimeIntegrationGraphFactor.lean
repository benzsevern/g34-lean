module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphPrimeIntegration
public import HodgeLean.Foundations.Motives.CorrespondenceIntegrationComposition

@[expose] public section

/-! # Original prime integration through its actual coefficient-one graph image
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original adjoint integration of a prime class is projection
integration of its actual coefficient-one graph image class.
Source: Fulton, Intersection Theory, §19.1; Hatcher, Algebraic Topology, §3.3. -/
theorem prime_integration_factors_through_graph (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hp : p ≤ nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (f : X ⟶ Y) (z : X.left) (hz : Order.coheight z = p) :
    gysin f nX nY p q hq hd (cycleComponentSheafClass X z hz) =
      gysin (X := gagam_product X Y) (Y := Y) (CartesianMonoidalCategory.snd X Y)
        (nX + nY) nY (p + nY) q hq (by omega)
        (ccm3_cycleClass (gagam_product X Y) (p + nY)
          (Function.locallyFinsuppWithin.single ((a2_graph f).left z) (1 : ℚ))) := by
  let P := gagam_product X Y
  let G := a2_graph f
  let S : P ⟶ Y := CartesianMonoidalCategory.snd X Y
  have hP : dim P.left = nX + nY := correspondence_product_dimension X Y nX nY hX hY
  have hgraph : gysin G nX (nX + nY) p (p + nY) (by omega) (by omega)
      (cycleComponentSheafClass X z hz) =
      ccm3_cycleClass P (p + nY)
        (Function.locallyFinsuppWithin.single (G.left z) (1 : ℚ)) := by
    simpa only [Nat.add_comm nY nX] using graph_prime_integration X Y nX nY p hX hY hp f z hz
  have hc := integration_comp G S nX (nX + nY) nY p (p + nY) q hP hY
    (by omega) hq (by omega) (by omega) (cycleComponentSheafClass X z hz)
  have hGS : G ≫ S = f := CartesianMonoidalCategory.lift_snd _ _
  rw [hGS, hgraph] at hc
  exact hc

end HodgeLean.Foundations.Motives
