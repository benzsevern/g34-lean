module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs
public import HodgeLean.RealDefs.TopDegreeRank
public import HodgeLean.RealDefs.PointClassConstant
public import HodgeLean.RealDefs.ComplexFundamentalClass

@[expose] public section

/-! # Normalization of the top trace
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Top cohomology has a coordinate taking every point class to one. -/
theorem exists_normalized_top_coordinate (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) :
    ∃ I : HQ X (2 * n) ≃ₗ[ℚ] ℚ,
      ∀ (x : X.left) (hx : Order.coheight x = n),
        I (cycleComponentSheafClass X x hx) = 1 := by
  classical
  letI : SmoothOfRelativeDimension n X.hom := by
    rw [← hX]
    infer_instance
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  letI := complexPointsPreconnected.preconnected X
  have hr : Module.finrank ℚ (HQ X (2 * n)) = 1 :=
    j5d_finrank_HQ_top complexPointsPreconnected X n
  letI : Module.Finite ℚ (HQ X (2 * n)) := Module.finite_of_finrank_eq_succ hr
  obtain ⟨x, _, hxc⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty (α := X.left))
  have hx : Order.coheight x = n :=
    SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed (f := X.hom) x hxc
  let v : HQ X (2 * n) := cycleComponentSheafClass X x hx
  obtain ⟨w, hw⟩ := j5c_exists_complexFundamentalClass X n
  have hv : v ≠ 0 := cycleComponentSheafClass_ne_zero_of_fundamentalClass X n x hx w hw
  let e : HQ X (2 * n) ≃ₗ[ℚ] ℚ :=
    LinearEquiv.ofFinrankEq (R := ℚ) (HQ X (2 * n)) ℚ (by simpa only [Module.finrank_self] using hr)
  have hev : e v ≠ 0 := fun h => hv (e.injective (h.trans e.map_zero.symm))
  let I := e.trans (LinearEquiv.smulOfNeZero ℚ ℚ (e v)⁻¹ (inv_ne_zero hev))
  have hIv : I v = 1 := by
    change (e v)⁻¹ * e v = 1
    exact inv_mul_cancel₀ hev
  refine ⟨I, fun z hz => ?_⟩
  rw [cycleComponentSheafClass_eq_of_coheight_eq X n z x hz hx]
  exact hIv

/-- The selected trace takes every top-codimension point class to one. -/
theorem trace_point_normalization (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) :
    ∀ (x : X.left) (hx : Order.coheight x = n),
      trace X n (cycleComponentSheafClass X x hx) = 1 := by
  obtain ⟨I, hI⟩ := exists_normalized_top_coordinate X n hX
  have hex : ∃ t : HQ X (2 * n) →ₗ[ℚ] ℚ,
      ∀ (x : X.left) (hx : Order.coheight x = n),
        t (cycleComponentSheafClass X x hx) = 1 := ⟨I.toLinearMap, hI⟩
  exact Classical.epsilon_spec hex

/-- Point normalization determines a rational linear functional in top degree. -/
theorem eq_trace_of_point_normalization (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) (t : HQ X (2 * n) →ₗ[ℚ] ℚ)
    (ht : ∀ (x : X.left) (hx : Order.coheight x = n),
      t (cycleComponentSheafClass X x hx) = 1) : t = trace X n := by
  classical
  letI : SmoothOfRelativeDimension n X.hom := by
    rw [← hX]
    infer_instance
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨I, hI⟩ := exists_normalized_top_coordinate X n hX
  obtain ⟨x, _, hxc⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty (α := X.left))
  have hx : Order.coheight x = n :=
    SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed (f := X.hom) x hxc
  let v : HQ X (2 * n) := cycleComponentSheafClass X x hx
  have hrep (a : HQ X (2 * n)) : a = I a • v := by
    apply I.injective
    rw [map_smul, hI x hx, smul_eq_mul, mul_one]
  apply LinearMap.ext
  intro a
  rw [hrep a, map_smul, map_smul, ht x hx, trace_point_normalization X n hX x hx]

/-- The normalized trace is injective in top degree. -/
theorem trace_injective (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) : Function.Injective (trace X n) := by
  obtain ⟨I, hI⟩ := exists_normalized_top_coordinate X n hX
  have heq := eq_trace_of_point_normalization X n hX I.toLinearMap hI
  rw [← heq]
  exact I.injective

end HodgeLean.Foundations.Motives
