module

public import HodgeLean.Foundations.Motives.CorrespondenceEtaleTrace
public import HodgeLean.Foundations.Motives.CorrespondenceEtaleGenericDegree
public import HodgeLean.Foundations.Motives.CorrespondenceCycleSingle

@[expose] public section

/-! # Prime trace transport in codimension zero for finite etale maps
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Finite etale prime trace adjunction in codimension zero uses the original
generic residue degree and every complementary cohomology class.
Source: Fulton, Intersection Theory, second edition, §§1.4, 19.1. -/
theorem prime_pushforward_trace_finite_etale_zero
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left]
    (z : X.left) (hz : Order.coheight z = 0) (b : HQ Y (2 * n)) :
    pairing Y n 0 n (by omega)
        (ccm3_cycleClass Y 0 (a1p_pushforward f.left
          (Function.locallyFinsuppWithin.single z (1 : ℚ)))) b =
      pairing X n 0 n (by omega)
        (cycleComponentSheafClass X z hz) (homPullback f (2 * n) b) := by
  letI : SmoothOfRelativeDimension n X.hom := by rw [← hX]; infer_instance
  letI : SmoothOfRelativeDimension n Y.hom := by rw [← hY]; infer_instance
  obtain rfl := eq_genericPoint_of_coheight_zero z hz
  have hgen : f.left (genericPoint X.left) = genericPoint Y.left := by
    have h := flat_image_mem_genericPoints f.left (genericPoint X.left)
      (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using h
  rw [a1p_pushforward_single, one_mul, hgen,
    cycleClass_single Y 0 (genericPoint Y.left) (coheight_genericPoint Y.left),
    cycleComponentSheafClass_generic, cycleComponentSheafClass_generic]
  change pairing Y n 0 n _ ((a1p_degree f.left (genericPoint X.left) : ℚ) • cupUnit Y) b =
    pairing X n 0 n _ (cupUnit X) (homPullback f (2 * n) b)
  unfold pairing
  have huY : (cupProductOf Y).cup (show 0 + 2 * n = 2 * n by omega)
      (cupUnit Y) b = b := (cupProductOf Y).one_cup b
  have huX : (cupProductOf X).cup (show 0 + 2 * n = 2 * n by omega)
      (cupUnit X) (homPullback f (2 * n) b) = homPullback f (2 * n) b :=
    (cupProductOf X).one_cup _
  rw [map_smul, LinearMap.smul_apply, huY, huX, map_smul, smul_eq_mul]
  letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  letI : ConnectedSpace (ComplexPoint Y) := AlgebraicGeometry.ComplexPoint.connectedSpace Y
  obtain ⟨y⟩ := (inferInstance : Nonempty (ComplexPoint Y))
  rw [trace_homPullback_finite_etale X Y n hX hY f y b,
    finite_etale_complex_fibre_card_eq_generic_degree X Y f y]

#print axioms prime_pushforward_trace_finite_etale_zero
end HodgeLean.Foundations.Motives
