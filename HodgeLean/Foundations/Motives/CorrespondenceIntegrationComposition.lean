module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegration

@[expose] public section

/-! # Composition of adjoint integration
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Integration along a composite is successive integration. -/
theorem integration_comp {X Y Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Y) (g : Y ⟶ Z) (nX nY nZ p q k : ℕ)
    (hY : TopologicalSpace.dim Y.left = nY) (hZ : TopologicalSpace.dim Z.left = nZ)
    (hq : q ≤ nY) (hk : k ≤ nZ)
    (hf : p + nY = q + nX) (hg : q + nZ = k + nY)
    (a : HQ X (2 * p)) :
    gysin (f ≫ g) nX nZ p k hk (by omega) a =
      gysin g nY nZ q k hk hg (gysin f nX nY p q hq hf a) := by
  symm
  apply integration_eq_of_pairing (f ≫ g) nX nZ p k hZ hk (by omega)
  intro c
  rw [integration_pairing g nY nZ q k hZ hk hg]
  rw [integration_pairing_indexed f nX nY p q (nZ - k) hY hq hf (by omega),
    spec_homPullback_comp, LinearMap.comp_apply]

/-- Identity integration fixes every class in its geometric range. -/
theorem integration_id (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p : ℕ) (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n)
    (a : HQ X (2 * p)) : gysin (𝟙 X) n n p p hp (by omega) a = a := by
  symm
  apply integration_eq_of_pairing (𝟙 X) n n p p hX hp (by omega)
  intro c
  rw [spec_homPullback_id, LinearMap.id_apply]

end HodgeLean.Foundations.Motives
