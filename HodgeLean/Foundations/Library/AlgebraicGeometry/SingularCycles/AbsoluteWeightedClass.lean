module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AbsoluteSheafComparison

@[expose] public section

/-! # The weighted supported component class
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false
attribute [local irreducible] HodgeLean.Adapters.ccm4_supportHModule

open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
open AlgebraicGeometry.ComplexPoint HodgeLean.Adapters HodgeLean.RealDefs
open scoped Classical
namespace AlgebraicGeometry.SingularCycles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Sum the actual normalized component classes with the retained coefficients.
Source: Fulton, Intersection Theory, second edition, §§19.1–19.2. -/
def weightedSupportedClass (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (b : X.left →₀ ℚ) (k : ℕ) (hb : ∀ x ∈ b.support, Order.coheight x = k) :
    H_[absoluteClosedSupport X b]^(2 * k)(X; ℚ) :=
  ∑ x : b.support, b x • supportEnlarge X (component_le_absoluteClosedSupport X b x) (2 * k)
    (cycleComponentSupportedInjectiveClass X x (hb x x.2))

lemma weightedSupportedClass_forget (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (b : X.left →₀ ℚ) (k : ℕ) (hb : ∀ x ∈ b.support, Order.coheight x = k) :
    ComplexPoint.forgetSupport ℚ X (absoluteClosedSupport X b) (2 * k)
      (weightedSupportedClass X b k hb) =
      ∑ x : b.support, b x • cycleComponentSheafClass X x (hb x x.2) := by
  rw [weightedSupportedClass, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_rat_smul, ← forgetSupport_restrict]
  rfl

lemma weightedSupportedClass_algebraic (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (b : X.left →₀ ℚ) (k : ℕ) (hb : ∀ x ∈ b.support, Order.coheight x = k) :
    ComplexPoint.forgetSupport ℚ X (absoluteClosedSupport X b) (2 * k)
      (weightedSupportedClass X b k hb) ∈ algebraicCycleClassSpan X k := by
  rw [weightedSupportedClass_forget]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.smul_mem
  exact (le_sSup ⟨x.1, hb x x.2, rfl⟩ :
    Submodule.span ℚ {cycleComponentSheafClass X x (hb x x.2)} ≤ algebraicCycleClassSpan X k)
    (Submodule.mem_span_singleton_self _)

end AlgebraicGeometry.SingularCycles
