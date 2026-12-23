module

public import HodgeLean.Foundations.Program.CompensationAssemblyContraction
public import HodgeLean.Foundations.Program.CompensationAssemblyProduct
public import HodgeLean.Foundations.Program.CompensationAssemblyIntegration

@[expose] public section

/-! # Span-preservation amendment: data

The degree-one product identification chosen from the checked
`cq_degree_one_product_equiv`, and the exterior-contraction projection built from it
for an arbitrary rational top-degree isomorphism of the surface.
-/

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 10000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

/-- The degree-one Künneth identification `H¹(A) × H¹(Y) ≃ H¹(A × Y)` whose two
restrictions are the factor pullbacks, chosen from the checked existence statement.
Source: Hatcher, Algebraic Topology, Theorem 3.15; `cq_degree_one_product_equiv`. -/
def cq_span_productEquiv (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] :
    (HQ A 1 × HQ Y 1) ≃ₗ[ℚ] HQ (A ⊗ Y) 1 :=
  (cq_degree_one_product_equiv A Y).choose

/-- The projection `H¹⁰(A × Y) → H⁶(A)`: exterior Künneth component of bidegree
`(6,4)` followed by the given top-degree isomorphism `I` of the surface.
Source: Hatcher, Algebraic Topology, §3.3; `cq_projectionMap`. -/
def cq_span_projection (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) : HQ (A ⊗ Y) 10 →ₗ[ℚ] HQ A 6 :=
  cq_projectionMap A Y I (cq_span_productEquiv A Y)

variable (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

/-- The chosen identification restricts to the first factor pullback.
Source: `cq_degree_one_product_equiv`. -/
theorem cq_span_productEquiv_fst (a : HQ A 1) :
    cq_span_productEquiv A Y (a, 0) = homPullback (fst A Y) 1 a :=
  (cq_degree_one_product_equiv A Y).choose_spec.1 a

/-- The chosen identification restricts to the second factor pullback.
Source: `cq_degree_one_product_equiv`. -/
theorem cq_span_productEquiv_snd (b : HQ Y 1) :
    cq_span_productEquiv A Y (0, b) = homPullback (snd A Y) 1 b :=
  (cq_degree_one_product_equiv A Y).choose_spec.2 b

example := @cq_span_productEquiv_fst
example := @cq_span_productEquiv_snd

/-- The surviving `(6,4)` evaluation of the defined projection.
Source: `cq_projectionMap_cross`. -/
theorem cq_span_projection_cross (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (a : HQ A 6) (b : HQ Y 4) :
    cq_span_projection A Y I (cq_cross A Y 6 4 a b) = I b • a :=
  cq_projectionMap_cross A Y I _ (cq_span_productEquiv_fst A Y)
    (cq_span_productEquiv_snd A Y) a b

example := @cq_span_projection_cross

/-! ## Nondegeneracy checks -/

/-- The defined projection is not the zero map once `H⁶(A)` is nonzero: it sends
`a × I⁻¹(1)` back to `a`. -/
example (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (a : HQ A 6) (ha : a ≠ 0) :
    cq_span_projection A Y I (cq_cross A Y 6 4 a (I.symm 1)) = a ∧
      cq_span_projection A Y I ≠ 0 := by
  have h : cq_span_projection A Y I (cq_cross A Y 6 4 a (I.symm 1)) = a := by
    rw [cq_span_projection_cross, LinearEquiv.apply_symm_apply, one_smul]
  refine ⟨h, fun h0 => ha ?_⟩
  rw [← h, h0, LinearMap.zero_apply]

/-- On an abelian sixfold, `H⁶(A;ℚ)` has rank `C(12,6) = 924`, so the target of the
projection is not a zero space. -/
example (hA : TopologicalSpace.dim A.left = 6) : Module.finrank ℚ (HQ A 6) = 924 := by
  let hT := torusCohomology_cupProductOf A
  let := hT.finite
  have h1 : Module.finrank ℚ (HQ A 1) = 12 := by
    simpa only [hA] using hT.finrank_eq
  rw [← (hT.cupWedgeEquiv 6).finrank_eq, exteriorPower.finrank_eq, h1]
  decide

/-- On an abelian surface, `H⁴(Y;ℚ)` has rank one, so rational isomorphisms
`H⁴(Y;ℚ) ≃ ℚ` exist; none of them is zero. -/
example (hY : TopologicalSpace.dim Y.left = 2) : Module.finrank ℚ (HQ Y 4) = 1 := by
  let hT := torusCohomology_cupProductOf Y
  let := hT.finite
  have h1 : Module.finrank ℚ (HQ Y 1) = 4 := by
    simpa only [hY] using hT.finrank_eq
  rw [← (hT.cupWedgeEquiv 4).finrank_eq, exteriorPower.finrank_eq, h1]
  decide

/-- A normalized integration exists, so the amended bundle below has an `I` that is not
an arbitrary rescaling. Source: `cq_surface_integration`. -/
example (hY : TopologicalSpace.dim Y.left = 2) :
    ∃ I : HQ Y 4 ≃ₗ[ℚ] ℚ, ∀ c : AlgebraicCycle Y.left ℚ,
      (∀ x, c x ≠ 0 → Order.coheight x = 2) →
      I (ccm3_cycleClass Y 2 c) = AlgebraicCycle.degree Y.hom c :=
  cq_surface_integration Y hY

end HodgeLean.Foundations.Program
