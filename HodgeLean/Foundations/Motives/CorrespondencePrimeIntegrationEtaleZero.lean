module

public import HodgeLean.Foundations.Motives.CorrespondencePrimeTraceEtaleZero
public import HodgeLean.Foundations.Motives.CorrespondencePrimeTraceProperDominantZero
public import HodgeLean.Foundations.Motives.CorrespondencePrimePushGeometry
public import HodgeLean.Foundations.Motives.CorrespondenceIntegration

@[expose] public section

/-! # Original adjoint integration of codimension-zero primes under finite etale maps
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Original proper integration of a codimension-zero prime has its
original residue-field degree as coefficient.
Source: Fulton, Intersection Theory, second edition, §§1.4 and 19.1. -/
theorem prime_integration_proper_zero
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [IsProper f.left]
    (z : X.left) (hz : Order.coheight z = 0) (hdeg : a1p_degree f.left z ≠ 0) :
    let hy := prime_push_nonzero_degree_coheight X Y n n 0 0 hX hY
      (by omega) (by omega) (by omega) f z hz hdeg
    gysin f n n 0 0 (by omega) (by omega) (cycleComponentSheafClass X z hz) =
      (a1p_degree f.left z : ℚ) • cycleComponentSheafClass Y (f.left z) hy := by
  dsimp only
  symm
  apply integration_eq_of_pairing f n n 0 0 hY (by omega) (by omega)
  intro b
  have hy := prime_push_nonzero_degree_coheight X Y n n 0 0 hX hY
    (by omega) (by omega) (by omega) f z hz hdeg
  have hgen : f.left (genericPoint X.left) = genericPoint Y.left := by
    rw [← eq_genericPoint_of_coheight_zero z hz]
    exact eq_genericPoint_of_coheight_zero (f.left z) hy
  have ht := prime_pushforward_trace_proper_dominant_zero X Y n hX hY f hgen z hz b
  rw [prime_pushforward_cycleClass_formula X Y n n 0 0 hX hY (by omega) (by omega)
    (by omega) f z hz, dif_pos hy] at ht
  exact ht

/-- Original finite etale integration of a codimension-zero prime has its
original residue-field degree as coefficient.
Source: Fulton, Intersection Theory, second edition, §§1.4 and 19.1. -/
theorem prime_integration_finite_etale_zero
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left]
    (z : X.left) (hz : Order.coheight z = 0) (hdeg : a1p_degree f.left z ≠ 0) :
    let hy := prime_push_nonzero_degree_coheight X Y n n 0 0 hX hY
      (by omega) (by omega) (by omega) f z hz hdeg
    gysin f n n 0 0 (by omega) (by omega) (cycleComponentSheafClass X z hz) =
      (a1p_degree f.left z : ℚ) • cycleComponentSheafClass Y (f.left z) hy := by
  exact prime_integration_proper_zero X Y n hX hY f z hz hdeg

end HodgeLean.Foundations.Motives
