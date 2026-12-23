module

public import HodgeLean.Foundations.Program.SchoenCycleS1i4PreProofs
public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalRankDescent

@[expose] public section

/-! # Faithful flatness for the existing native analytic germ comparison -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Program
open scoped TensorProduct
namespace HodgeLean.Foundations.LefschetzOneOne

/-- The native centered-chart germ comparison is faithfully flat. -/
theorem nativeAnalyticGerm_faithfullyFlat (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p : AlgebraicGeometry.ComplexPoint X) :
    letI := (s2e_stalk_nativeAnalyticGerm X d p).toAlgebra
    Module.FaithfullyFlat (X.left.presheaf.stalk p.underlying) (s2e_nativeAnalyticGermRing d) := by
  have horder (N : ℕ) (a : X.left.presheaf.stalk p.underlying)
      (ha : s2e_stalk_nativeAnalyticGerm X d p a ∈
        IsLocalRing.maximalIdeal (s2e_nativeAnalyticGermRing d) ^ N) :
      a ∈ IsLocalRing.maximalIdeal (X.left.presheaf.stalk p.underlying) ^ N :=
    s2e_s1i4_order_reflection_aux X d p N
      (s2e_s1i4_algebraic_representatives_aux X d p N) a ha
  have hflat := s2e_s1i4_native_flat_aux X d p
    (s2e_s1i4_native_noetherian_aux d) (s2e_s1i4_extended_maximal_aux X d p)
    (s2e_actualAnalytic_adic_stalkMap_of X d p)
    (s2e_s1i4_adic_bijective_aux X d p horder)
  exact s2e_s1i4_native_faithfullyFlat_aux X d p hflat

/-- Rank-one native base change gives a rank-one module over the actual algebraic stalk. -/
theorem algebraicStalk_rankOne_of_nativeBaseChange (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p : AlgebraicGeometry.ComplexPoint X)
    (M : Type*) [AddCommGroup M] [Module (X.left.presheaf.stalk p.underlying) M]
    [Module.Finite (X.left.presheaf.stalk p.underlying) M]
    (e : letI := (s2e_stalk_nativeAnalyticGerm X d p).toAlgebra
      (s2e_nativeAnalyticGermRing d ⊗[X.left.presheaf.stalk p.underlying] M) ≃ₗ[
        s2e_nativeAnalyticGermRing d] s2e_nativeAnalyticGermRing d) :
    Nonempty (M ≃ₗ[X.left.presheaf.stalk p.underlying]
      X.left.presheaf.stalk p.underlying) := by
  letI := (s2e_stalk_nativeAnalyticGerm X d p).toAlgebra
  letI := nativeAnalyticGerm_faithfullyFlat X d p
  exact local_rankOne_of_faithfullyFlat_baseChange
    (X.left.presheaf.stalk p.underlying) (s2e_nativeAnalyticGermRing d) M e

#print axioms nativeAnalyticGerm_faithfullyFlat
#print axioms algebraicStalk_rankOne_of_nativeBaseChange
end HodgeLean.Foundations.LefschetzOneOne
