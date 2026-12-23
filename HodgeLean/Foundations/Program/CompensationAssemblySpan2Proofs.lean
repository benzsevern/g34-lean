module

public import HodgeLean.Foundations.Program.CompensationAssemblySpan2Defs
public import HodgeLean.Foundations.Program.CompensationAssemblySurfacePrime
public import HodgeLean.Foundations.Program.CompensationAssemblyProjectionLift
public import HodgeLean.Foundations.Program.CompensationAssemblyRelativeGerm
public import HodgeLean.Foundations.Program.CompensationAssemblySpan
public import HodgeLean.Foundations.Program.CompensationAssemblyMembership
public import HodgeLean.Foundations.Program.CompensationAssemblySpan2Local

@[expose] public section

/-! # Span-preservation: proofs -/

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 10000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

variable (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

set_option backward.isDefEq.respectTransparency false in
theorem cq_span_prime_multiple_aux
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (x : (A ⊗ Y).left) (hx : Order.coheight x = 5)
    (himage : Order.coheight ((fst A Y).left x) = 3) :
    ∃ r : ℚ, cq_surfaceProjection A Y hY I 6 (cycleComponentSheafClass (A ⊗ Y) x hx) =
      r • cycleComponentSheafClass A ((fst A Y).left x) himage := by
  obtain ⟨c, hc⟩ := cq_surfaceProjection_prime_supported A Y hY I x hx
  obtain ⟨r, hr⟩ := cq_span_relative_multiple A ((fst A Y).left x) 3 himage c
  refine ⟨r, ?_⟩
  apply (cupComparison A 6).injective
  rw [← hc, hr, map_smul, map_smul]
  congr 1
  exact (ccm16_supportedComparison_forget A
    (cycleComponentAnalyticClosedSupport A ((fst A Y).left x)) 6
    (cycleComponentSupportedInjectiveClass A ((fst A Y).left x) himage)).trans
      (bh11_cupComparison_eq_raw A 6
        (cycleComponentSheafClass A ((fst A Y).left x) himage)).symm

theorem cq_span_prime_mem_aux
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (x : (A ⊗ Y).left) (hx : Order.coheight x = 5) :
    cq_surfaceProjection A Y hY I 6 (cycleComponentSheafClass (A ⊗ Y) x hx) ∈
      algebraicCycleClassSpan A 3 := by
  classical
  by_cases himage : Order.coheight ((fst A Y).left x) = 3
  · obtain ⟨r, hr⟩ := cq_span_prime_multiple_aux A Y hA hY I x hx himage
    rw [hr]
    refine Submodule.smul_mem _ r ?_
    have hle : Submodule.span ℚ ({cycleComponentSheafClass A ((fst A Y).left x) himage} :
        Set (HQ A (2 * 3))) ≤ algebraicCycleClassSpan A 3 := by
      unfold algebraicCycleClassSpan
      exact le_sSup ⟨(fst A Y).left x, himage, rfl⟩
    exact hle (Submodule.subset_span (Set.mem_singleton _))
  · obtain ⟨e, heA, heY⟩ := cq_degree_one_product_equiv A Y
    rw [← cq_projectionMap_eq_surfaceProjection A Y hY I e heA heY,
      cq_projection_prime_zero A Y hA hY I e heA heY x hx himage]
    exact Submodule.zero_mem _

theorem cq_span_surfaceProjection_le_aux
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) :
    (algebraicCycleClassSpan (A ⊗ Y) 5).map (cq_surfaceProjection A Y hY I 6) ≤
      algebraicCycleClassSpan A 3 := by
  apply Submodule.map_le_iff_le_comap.mpr
  rw [algebraicCycleClassSpan]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  exact cq_span_prime_mem_aux A Y hA hY I x hx

theorem cq_span_projection_le_aux
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) :
    (algebraicCycleClassSpan (A ⊗ Y) 5).map (cq_span_projection A Y I) ≤
      algebraicCycleClassSpan A 3 := by
  rw [cq_span_projection, cq_projectionMap_eq_surfaceProjection A Y hY I _
    (cq_span_productEquiv_fst A Y) (cq_span_productEquiv_snd A Y)]
  exact cq_span_surfaceProjection_le_aux A Y hA hY I

theorem cq_span_projection_pushforward_aux
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2) :
    ∃ (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (P : HQ (A ⊗ Y) 10 →ₗ[ℚ] HQ A 6),
      (∀ (c : AlgebraicCycle Y.left ℚ),
        (∀ x, c x ≠ 0 → Order.coheight x = 2) →
        I (ccm3_cycleClass Y 2 c) = AlgebraicCycle.degree Y.hom c) ∧
      (∀ (a : HQ A 6) (b : HQ Y 4), P (cq_cross A Y 6 4 a b) = I b • a) ∧
      (∀ (i j : ℕ) (hij : i + j = 10), j ≠ 4 →
        ∀ (a : HQ A i) (b : HQ Y j),
          P (HQ.castEquiv (A ⊗ Y) hij (cq_cross A Y i j a b)) = 0) ∧
      (algebraicCycleClassSpan (A ⊗ Y) 5).map P ≤ algebraicCycleClassSpan A 3 := by
  obtain ⟨I, hI⟩ := cq_surface_integration Y hY
  exact ⟨I, cq_span_projection A Y I, hI, cq_span_projection_cross A Y I,
    cq_projectionMap_cross_ne A Y I _ (cq_span_productEquiv_fst A Y)
      (cq_span_productEquiv_snd A Y),
    cq_span_projection_le_aux A Y hA hY I⟩

end HodgeLean.Foundations.Program
